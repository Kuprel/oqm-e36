module

public import E36.Pure

/-!
# E36, mixed inputs: the crossed cut

Let `K = U ⊗ 1` act on `X × Y` with `X = A × A'` and `Y = B × B'`. In the matrix entry
`(K G)^Γ (x, y) (x', y')` the gate acts on `x` and `y'`, which are a row index and a column index of
the partial transpose. So `(K G)^Γ`, with its indices regrouped by `crossed`, is the coefficient
matrix obtained by applying the gate to that of `G^Γ`: the index `y` is an ancilla on Alice's side
and `x'` is one on Bob's side. The bound for vectors in `E36.Pure` therefore gives
`‖(K G)^Γ‖₁ ≤ κ ‖G^Γ‖₁` for every matrix `G`. Adjoints give the same bound for `G Kᴴ`, and both
together give `‖(K ρ Kᴴ)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁`.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E36

/-- The matrix `Z` on `(A × A') × (B × B')` with its indices regrouped: the row index `(x, y)` is
read as `(x.1, (x.2, y))` and the column index `(x', y')` as `(y'.1, (y'.2, x'))`. -/
def crossed {A A' B B' : Type*} (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    Matrix (A × (A' × (B × B'))) (B × (B' × (A × A'))) ℂ :=
  Z.submatrix (Equiv.prodAssoc A A' (B × B')).symm
    ((Equiv.prodAssoc B B' (A × A')).symm.trans (Equiv.prodComm (B × B') (A × A')))

/-- Regrouping the indices does not change the trace norm. -/
theorem traceNorm_crossed {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B']
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceNorm (crossed Z) = traceNorm Z :=
  traceNorm_submatrix_equiv _ _ _

/-- Across the crossed cut, multiplication by `K = U ⊗ 1` is the action of the gate on a vector. -/
theorem crossed_partialTranspose_mul {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B]
    [Fintype B'] [DecidableEq A'] [DecidableEq B'] (U : Matrix (A × B) (A × B) ℂ)
    (G : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    crossed (partialTranspose (withAncillas U A' B' * G)) =
      gate U (crossed (partialTranspose G)) := by
  ext ⟨a, a', y⟩ ⟨b, b', x'⟩
  exact withAncillas_mulVec U (fun r => G r (x', y)) (a, a') (b, b')

/-- The partial transpose commutes with the adjoint. -/
theorem partialTranspose_conjTranspose {X Y : Type*} (ρ : Matrix (X × Y) (X × Y) ℂ) :
    partialTranspose ρᴴ = (partialTranspose ρ)ᴴ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rfl

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

/-- Multiplying any matrix `G` by `K = U ⊗ 1` on the left raises the trace norm of the partial
transpose by at most the factor `κ`. -/
theorem ProductBound.traceNorm_mul_le {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ}
    (h : ProductBound U κ) (G : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceNorm (partialTranspose (withAncillas U A' B' * G)) ≤
      κ * traceNorm (partialTranspose G) := by
  rw [← traceNorm_crossed, crossed_partialTranspose_mul, ← traceNorm_crossed (partialTranspose G)]
  exact h.traceNorm_gate_le _

/-- The same bound for multiplication by `Kᴴ` on the right, by taking adjoints. -/
theorem ProductBound.traceNorm_mul_conjTranspose_le {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ}
    (h : ProductBound U κ) (G : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceNorm (partialTranspose (G * (withAncillas U A' B')ᴴ)) ≤
      κ * traceNorm (partialTranspose G) := by
  have h1 := h.traceNorm_mul_le Gᴴ
  rwa [partialTranspose_conjTranspose, traceNorm_conjTranspose, ← traceNorm_conjTranspose,
    ← partialTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h1

/-- For every matrix `ρ`, `‖(K ρ Kᴴ)^Γ‖₁ ≤ κ² ‖ρ^Γ‖₁`. -/
theorem ProductBound.traceNorm_conj_le {U : Matrix (A × B) (A × B) ℂ} {κ : ℝ}
    (h : ProductBound U κ) (hκ : 0 ≤ κ)
    (ρ : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceNorm (partialTranspose (withAncillas U A' B' * ρ * (withAncillas U A' B')ᴴ)) ≤
      κ ^ 2 * traceNorm (partialTranspose ρ) :=
  calc traceNorm (partialTranspose (withAncillas U A' B' * ρ * (withAncillas U A' B')ᴴ))
      ≤ κ * traceNorm (partialTranspose (withAncillas U A' B' * ρ)) :=
        h.traceNorm_mul_conjTranspose_le _
    _ ≤ κ * (κ * traceNorm (partialTranspose ρ)) :=
        mul_le_mul_of_nonneg_left (h.traceNorm_mul_le ρ) hκ
    _ = κ ^ 2 * traceNorm (partialTranspose ρ) := by ring

end E36
