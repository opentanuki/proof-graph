module

public import Std.Sat.CNF

/-!
# Three pigeons in two holes

The formula below encodes seating three pigeons in two holes so that every
pigeon has a hole and no hole holds two pigeons. It has no satisfying
assignment, which an external SAT solver certifies, and the theorem below
derives from this that no map from three elements to two is injective.
-/

@[expose] public section

open Std.Sat

namespace PigeonholeExample

/-- The variable that is true when pigeon `i` sits in hole `j`, for pigeons
`0`, `1`, `2` and holes `0`, `1`. -/
def seat (i j : Nat) : Nat := 2 * i + j

/-- For each pigeon `i`, the clause stating that it sits in hole `0` or hole `1`. -/
def pigeonClauses : List (CNF.Clause Nat) :=
  (List.range 3).map fun i => CNF.Clause.ofLiterals [(seat i 0, true), (seat i 1, true)]

/-- For each hole `j` and pigeons `i < k`, the clause stating that `i` and `k`
do not both sit in `j`. -/
def holeClauses : List (CNF.Clause Nat) :=
  (List.range 2).flatMap fun j => (List.range 3).flatMap fun i =>
    (List.range 3).filterMap fun k =>
      if i < k then some (CNF.Clause.ofLiterals [(seat i j, false), (seat k j, false)]) else none

/-- The pigeon clauses followed by the hole clauses. -/
def pigeonhole : CNF Nat := { clauses := (pigeonClauses ++ holeClauses).toArray }

namespace Statements

/-- No assignment satisfies every clause of `pigeonhole`. -/
abbrev PigeonholeUnsat : Prop := pigeonhole.Unsat

/-- If `pigeonhole` is unsatisfiable, then every map `f` from three elements to
two sends two different elements `i` and `j` to the same value. -/
abbrev NoInjection : Prop :=
  PigeonholeUnsat → ∀ f : Fin 3 → Fin 2, ∃ i j, i ≠ j ∧ f i = f j

end Statements
end PigeonholeExample
