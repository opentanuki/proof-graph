import PigeonholeExample.Specs

open Std.Sat

namespace PigeonholeExample.Proofs

/-- The assignment that seats pigeon `i` in hole `f i`. -/
def assignment (f : Fin 3 → Fin 2) : Nat → Bool
  | 0 => f 0 == 0 | 1 => f 0 == 1
  | 2 => f 1 == 0 | 3 => f 1 == 1
  | 4 => f 2 == 0 | 5 => f 2 == 1
  | _ => false

theorem eval_pigeonhole (a : Nat → Bool) : pigeonhole.eval a =
    ((a 0 || a 1) && (a 2 || a 3) && (a 4 || a 5) &&
     (!a 0 || !a 2) && (!a 0 || !a 4) && (!a 2 || !a 4) &&
     (!a 1 || !a 3) && (!a 1 || !a 5) && (!a 3 || !a 5)) := by
  simp [pigeonhole, pigeonClauses, holeClauses, seat, CNF.eval, CNF.Clause.eval,
    CNF.Clause.literals_ofLiterals, List.range, List.range.loop, Bool.and_assoc]

theorem satisfied (f : Fin 3 → Fin 2) (hf : ∀ i j, f i = f j → i = j) :
    pigeonhole.eval (assignment f) = true := by
  have h01 := hf 0 1
  have h02 := hf 0 2
  have h12 := hf 1 2
  rw [eval_pigeonhole]
  simp only [assignment]
  revert h01 h02 h12
  generalize f 0 = a, f 1 = b, f 2 = c
  revert a b c
  decide

theorem no_injection : Statements.NoInjection := by
  intro unsat f
  apply Classical.byContradiction
  intro none
  have hf : ∀ i j, f i = f j → i = j := fun i j e =>
    Classical.byContradiction fun ne => none ⟨i, j, ne, e⟩
  have := unsat (assignment f)
  rw [satisfied f hf] at this
  exact Bool.noConfusion this

end PigeonholeExample.Proofs
