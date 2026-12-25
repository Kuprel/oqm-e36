module

public import E36.MoreAnalysis

/-!
# E36, more: bridges between the formal definitions and the physics

* Local unitaries. `Γ((u ⊗ w) ρ (u ⊗ w)†) = (u ⊗ w̄) Γ(ρ) (u ⊗ w̄)†` with `w̄ = (w†)ᵀ` the entrywise
  conjugate, a unitary; so `‖ρ^Γ‖₁` is invariant under local unitaries, and it does not depend on
  the local orthonormal bases in which the partial transpose is taken.
* The transpose convention. `ρ^{Γ_A} = (ρ^{Γ_B})ᵀ`, and the transpose keeps the trace norm.
* The trace norm is `Re Tr √(M† M)` with Mathlib's `CFC.sqrt`: a positive semidefinite square root
  `S` of `M† M` has `‖S‖₁ = Tr S`, and `S† S = M† M` has the same eigenvalues as `M† M`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

section Local

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- `Γ((u ⊗ w) ρ (u ⊗ w)†) = (u ⊗ w̄) Γ(ρ) (u ⊗ w̄)†` with `w̄ = (w†)ᵀ`. -/
theorem partialTranspose_kron_conj (u : Matrix X X ℂ) (w : Matrix Y Y ℂ)
    (ρ : Matrix (X × Y) (X × Y) ℂ) :
    partialTranspose ((u ⊗ₖ w) * ρ * (u ⊗ₖ w)ᴴ) =
      (u ⊗ₖ wᴴᵀ) * partialTranspose ρ * (u ⊗ₖ wᴴᵀ)ᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose, of_apply, Matrix.mul_apply, conjTranspose_apply,
    transpose_apply, kroneckerMap_apply, Fintype.sum_prod_type, star_mul', star_star,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
/-- `w̄ = (w†)ᵀ` is an isometry when `w` is unitary. -/
theorem conjTranspose_transpose_mul_self {w : Matrix Y Y ℂ} (hw : w ∈ unitaryGroup Y ℂ) :
    (wᴴᵀ)ᴴ * wᴴᵀ = 1 := by
  have h : wᴴ * w = 1 := mem_unitaryGroup_iff'.1 hw
  rw [show (wᴴᵀ)ᴴ = wᵀ by ext; simp, ← transpose_mul, h, transpose_one]

/-- The trace norm is invariant under `M ↦ L M L†` for an isometry `L` whose adjoint is a
contraction. -/
theorem traceNorm_conj_isometry {n : Type} [Fintype n] [DecidableEq n] {L : Matrix n n ℂ}
    (hL : Lᴴ * L = 1) (hL' : IsContraction Lᴴ) (M : Matrix n n ℂ) :
    traceNorm (L * M * Lᴴ) = traceNorm M := by
  have hc : IsContraction L := by
    unfold IsContraction
    rw [hL, sub_self]
    exact PosSemidef.zero
  refine le_antisymm ((traceNorm_mul_contraction_le hL' _).trans
    (traceNorm_contraction_mul_le hc M)) ?_
  have h : M = Lᴴ * (L * M * Lᴴ) * L := by
    rw [show Lᴴ * (L * M * Lᴴ) * L = (Lᴴ * L) * M * (Lᴴ * L) by simp only [Matrix.mul_assoc], hL,
      Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [h]
  exact (traceNorm_mul_contraction_le hc _).trans (traceNorm_contraction_mul_le hL' _)

/-- Local unitary invariance: `‖Γ((u ⊗ w) ρ (u ⊗ w)†)‖₁ = ‖Γ(ρ)‖₁`. -/
theorem traceNorm_partialTranspose_kron_conj {u : Matrix X X ℂ} {w : Matrix Y Y ℂ}
    (hu : u ∈ unitaryGroup X ℂ) (hw : w ∈ unitaryGroup Y ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    traceNorm (partialTranspose ((u ⊗ₖ w) * ρ * (u ⊗ₖ w)ᴴ)) = traceNorm (partialTranspose ρ) := by
  rw [partialTranspose_kron_conj]
  have hu' : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have hL : (u ⊗ₖ wᴴᵀ)ᴴ * (u ⊗ₖ wᴴᵀ) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu', conjTranspose_transpose_mul_self hw,
      one_kronecker_one]
  have hL' : IsContraction (u ⊗ₖ wᴴᵀ)ᴴ :=
    ((isContraction_of_mem_unitaryGroup hu).kronecker
      (isContraction_of_mem_unitaryGroup hw).conjTranspose.transpose).conjTranspose
  exact traceNorm_conj_isometry hL hL' _

/-- Independence of the local bases: `‖Γ((u ⊗ w)† ρ (u ⊗ w))‖₁ = ‖Γ(ρ)‖₁`. -/
theorem traceNorm_partialTranspose_basis {u : Matrix X X ℂ} {w : Matrix Y Y ℂ}
    (hu : u ∈ unitaryGroup X ℂ) (hw : w ∈ unitaryGroup Y ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    traceNorm (partialTranspose ((u ⊗ₖ w)ᴴ * ρ * (u ⊗ₖ w))) = traceNorm (partialTranspose ρ) := by
  have hu' : uᴴ ∈ unitaryGroup X ℂ := Unitary.star_mem hu
  have hw' : wᴴ ∈ unitaryGroup Y ℂ := Unitary.star_mem hw
  have h := traceNorm_partialTranspose_kron_conj hu' hw' ρ
  rwa [← conjTranspose_kronecker, conjTranspose_conjTranspose] at h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- `ρ^{Γ_A} = (ρ^{Γ_B})ᵀ`. -/
theorem partialTransposeA_eq (ρ : Matrix (X × Y) (X × Y) ℂ) :
    partialTransposeA ρ = (partialTranspose ρ)ᵀ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rfl

/-- The transpose convention: `‖ρ^{Γ_A}‖₁ = ‖ρ^{Γ_B}‖₁`. -/
theorem traceNorm_partialTransposeA (ρ : Matrix (X × Y) (X × Y) ℂ) :
    traceNorm (partialTransposeA ρ) = traceNorm (partialTranspose ρ) := by
  rw [partialTransposeA_eq, traceNorm_transpose]

end Local

/-! ### The trace norm through the continuous functional calculus -/

/-- Equal Hermitian matrices have equal eigenvalues. -/
theorem eigenvalues_congr {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (h : P = Q) : hP.eigenvalues = hQ.eigenvalues := by
  subst h
  rfl

/-- A positive semidefinite square root `S` of `M† M` has `Re Tr S = ‖M‖₁`. -/
theorem traceNorm_of_sqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) {S : Matrix n n ℂ} (hS : S.PosSemidef) (h : S * S = Mᴴ * M) :
    traceNorm M = S.trace.re := by
  have h2 : Sᴴ * S = Mᴴ * M := by rw [hS.1.eq, h]
  have h1 : traceNorm S = traceNorm M := by
    unfold traceNorm
    rw [eigenvalues_congr (isHermitian_conjTranspose_mul_self S)
      (isHermitian_conjTranspose_mul_self M) h2]
  rw [← h1, traceNorm_posSemidef hS]

open scoped MatrixOrder in
/-- `‖M‖₁ = Re Tr √(M† M)`, with Mathlib's `CFC.sqrt`. -/
theorem traceNorm_eq_trace_cfc_sqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : traceNorm M = (CFC.sqrt (Mᴴ * M)).trace.re := by
  have hn : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self M)
  exact traceNorm_of_sqrt M (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _))
    (CFC.sqrt_mul_sqrt_self _ hn)

end E36
