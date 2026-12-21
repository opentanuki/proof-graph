module

public section

namespace QuaternionExample

/-- Integer coefficients in the ordered quaternion basis `1, i, j, k`. -/
structure Quaternion where
  re : Int
  i : Int
  j : Int
  k : Int

@[expose] def zero : Quaternion := ⟨0, 0, 0, 0⟩

/-- The Hamilton product over the integers, an instance of Open TANUKI map M000001. -/
@[expose] def mul (x y : Quaternion) : Quaternion :=
  ⟨x.re * y.re - x.i * y.i - x.j * y.j - x.k * y.k,
   x.re * y.i + x.i * y.re + x.j * y.k - x.k * y.j,
   x.re * y.j - x.i * y.k + x.j * y.re + x.k * y.i,
   x.re * y.k + x.i * y.j - x.j * y.i + x.k * y.re⟩

/-- A quaternion is zero when it equals the quaternion with four zero coordinates. -/
abbrev IsZero (x : Quaternion) : Prop := x = zero

namespace Statements

/-- Zero times any quaternion `x` is zero. -/
abbrev LeftZero : Prop := ∀ x, mul zero x = zero

/-- Any quaternion `x` times zero is zero. -/
abbrev RightZero : Prop := ∀ x, mul x zero = zero

/-- Multiplying any quaternion `x` by zero on either side gives zero. -/
abbrev ZeroProducts : Prop := ∀ x, mul zero x = zero ∧ mul x zero = zero

/-- If `x` is zero, then the product `xy` is zero for every `y`. -/
abbrev LeftAbsorbing : Prop := ∀ x y, IsZero x → IsZero (mul x y)

/-- The product satisfies `(xy)z = x(yz)` for all quaternions `x`, `y`, and `z`. -/
abbrev Associative : Prop := ∀ x y z, mul (mul x y) z = mul x (mul y z)

/-- Associativity implies `((wx)y)z = w(x(yz))` for all quaternions `w`, `x`, `y`, and `z`. -/
abbrev ReassociateFour : Prop :=
  Associative → ∀ w x y z, mul (mul (mul w x) y) z = mul w (mul x (mul y z))

end Statements
end QuaternionExample
