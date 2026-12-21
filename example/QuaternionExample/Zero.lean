module

public import QuaternionExample.Specs

public section

namespace QuaternionExample.Proofs

theorem left_zero : Statements.LeftZero := by
  intro x
  simp [mul, zero]

theorem right_zero : Statements.RightZero := by
  intro x
  simp [mul, zero]

end QuaternionExample.Proofs
