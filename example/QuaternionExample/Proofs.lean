module

public import QuaternionExample.Zero

namespace QuaternionExample.Proofs

private theorem combine_zero_products (x : Quaternion) :
    mul zero x = zero ∧ mul x zero = zero :=
  ⟨left_zero x, right_zero x⟩

public theorem zero_products : Statements.ZeroProducts := combine_zero_products

public theorem left_absorbing : Statements.LeftAbsorbing := by
  intro x y zero_x
  show mul x y = zero
  rw [show x = zero from zero_x]
  exact left_zero y

public theorem reassociate_four : Statements.ReassociateFour := by
  intro assoc w x y z
  exact (assoc (mul w x) y z).trans (assoc w x (mul y z))

end QuaternionExample.Proofs
