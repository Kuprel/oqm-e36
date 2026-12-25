module

public import E36.MoreCapacity

/-!
# E36, more: the unit ball of the atomic norm, and local isometries

The unit ball `{ψ | ‖M_ψ‖_{S₁} ≤ 1}` is convex (triangle inequality) and contains every normalized
product vector, so it contains their convex hull. Conversely, the Schmidt form writes `ψ` as
`∑_k s_k u_k ⊗ v_k` with unit vectors and `∑_k s_k = ‖M_ψ‖_{S₁} ≤ 1`; rescaling the weights to sum
one and using `0 = ½ (a ⊗ b) + ½ ((-a) ⊗ b)` puts `ψ` in the hull (`unitBall_vector`). Taking
coefficient matrices is a real-linear bijection, which gives the matrix form
(`unitBall_matrix`).

For isometries `V`, `W`, the coefficient matrix of `(V ⊗ W) ψ` is `V M_ψ Wᵀ`; both factors and
their adjoints are contractions, so the nuclear norm is unchanged, and so is the pure-state
logarithmic negativity `2 log₂ ‖M_ψ‖_{S₁}` (`localIsometry_general`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-! ### The unit ball -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Taking coefficient matrices is real-linear. -/
theorem isLinearMap_coeffMatrix : IsLinearMap ℝ (coeffMatrix : (X × Y → ℂ) → Matrix X Y ℂ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Scaling by a nonnegative real multiplies the trace norm by it. -/
theorem traceNorm_real_smul {s : ℝ} (hs : 0 ≤ s) (M : Matrix X Y ℂ) :
    traceNorm (s • M) = s * traceNorm M := by
  have h : s • M = (s : ℂ) • M := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [h, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hs]

/-- The unit ball of the atomic norm is convex. -/
theorem convex_unitBall : Convex ℝ {ψ : X × Y → ℂ | traceNorm (coeffMatrix ψ) ≤ 1} := by
  intro ψ hψ φ hφ s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hψ hφ ⊢
  rw [isLinearMap_coeffMatrix.map_add, isLinearMap_coeffMatrix.map_smul,
    isLinearMap_coeffMatrix.map_smul]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_real_smul hs, traceNorm_real_smul ht]
  nlinarith

/-- Normalized product vectors lie in the unit ball. -/
theorem productVectors_subset_unitBall :
    productVectors X Y ⊆ {ψ : X × Y → ℂ | traceNorm (coeffMatrix ψ) ≤ 1} := by
  rintro ψ ⟨a, b, ha, hb, rfl⟩
  exact (traceNorm_vecMulVec_unit ha hb).le

/-- `0 = ½ (a ⊗ b) + ½ ((-a) ⊗ b)` lies in the convex hull of the normalized product vectors. -/
theorem zero_mem_convexHull_productVectors [Nonempty X] [Nonempty Y] :
    (0 : X × Y → ℂ) ∈ convexHull ℝ (productVectors X Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have ha := sum_norm_sq_single x₀
  have hb := sum_norm_sq_single y₀
  have ha' : ∑ i, ‖(-(Pi.single x₀ 1 : X → ℂ)) i‖ ^ 2 = 1 := by
    simpa only [Pi.neg_apply, norm_neg] using ha
  have h := convex_convexHull ℝ (productVectors X Y)
    (subset_convexHull ℝ _ ⟨_, _, ha, hb, rfl⟩) (subset_convexHull ℝ _ ⟨_, _, ha', hb, rfl⟩)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, neg_mul, smul_neg,
    add_neg_cancel]

/-- A vector with `‖M_ψ‖_{S₁} ≤ 1` is a convex combination of normalized product vectors. -/
theorem mem_convexHull_of_traceNorm_le [Nonempty X] [Nonempty Y] {ψ : X × Y → ℂ}
    (hψ : traceNorm (coeffMatrix ψ) ≤ 1) : ψ ∈ convexHull ℝ (productVectors X Y) := by
  obtain ⟨s, u, v, hs, hu, hv, hM, hsum⟩ := exists_schmidt (coeffMatrix ψ)
  have hψ' : ψ = ∑ k, s k • (fun p : X × Y => u k p.1 * v k p.2) := by
    funext p
    have h := congrFun (congrFun hM p.1) p.2
    simp only [coeffMatrix, of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    exact h
  rcases (traceNorm_nonneg (coeffMatrix ψ)).lt_or_eq with h0 | h0
  · set t := traceNorm (coeffMatrix ψ) with ht
    have hmem : ∑ k, (s k / t) • (fun p : X × Y => u k p.1 * v k p.2) ∈
        convexHull ℝ (productVectors X Y) :=
      (convex_convexHull ℝ _).sum_mem (fun k _ => div_nonneg (hs k) h0.le)
        (by rw [← Finset.sum_div, hsum, div_self h0.ne'])
        (fun k _ => subset_convexHull ℝ _ ⟨u k, v k, hu k, hv k, rfl⟩)
    have hψ'' : ψ = t • ∑ k, (s k / t) • (fun p : X × Y => u k p.1 * v k p.2) := by
      rw [Finset.smul_sum, hψ']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      congr 1
      field_simp
    rw [hψ'']
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem zero_mem_convexHull_productVectors hmem
      ⟨h0.le, hψ⟩
  · have hM0 : coeffMatrix ψ = 0 := by
      by_contra hne
      exact (traceNorm_pos hne).ne' h0.symm
    have hψ0 : ψ = 0 := by
      funext p
      exact congrFun (congrFun hM0 p.1) p.2
    rw [hψ0]
    exact zero_mem_convexHull_productVectors

/-- **The unit ball of `‖·‖₁` is the convex hull of the normalized product vectors.** -/
theorem unitBall_vector [Nonempty X] [Nonempty Y] :
    {ψ : X × Y → ℂ | traceNorm (coeffMatrix ψ) ≤ 1} = convexHull ℝ (productVectors X Y) :=
  Set.Subset.antisymm (fun _ hψ => mem_convexHull_of_traceNorm_le hψ)
    (convexHull_min productVectors_subset_unitBall convex_unitBall)

/-- **The nuclear-norm unit ball is the convex hull of the coefficient matrices of the normalized
product vectors.** -/
theorem unitBall_matrix [Nonempty X] [Nonempty Y] :
    {M : Matrix X Y ℂ | traceNorm M ≤ 1} = convexHull ℝ (coeffMatrix '' productVectors X Y) := by
  rw [← isLinearMap_coeffMatrix.image_convexHull, ← unitBall_vector]
  ext M
  constructor
  · intro hM
    exact ⟨fun p => M p.1 p.2, hM, rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact hψ

/-! ### Local isometries -/

omit [DecidableEq X] [DecidableEq Y] in
/-- The coefficient matrix of `(V ⊗ W) ψ` is `V M_ψ Wᵀ`. -/
theorem coeffMatrix_kron_mulVec {X' Y' : Type} (V : Matrix X' X ℂ) (W : Matrix Y' Y ℂ)
    (ψ : X × Y → ℂ) : coeffMatrix ((V ⊗ₖ W) *ᵥ ψ) = V * coeffMatrix ψ * Wᵀ := by
  ext x' y'
  simp only [coeffMatrix, of_apply, mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Isometries on both sides preserve the trace norm: `‖V M Wᵀ‖₁ = ‖M‖₁`. -/
theorem traceNorm_isometry_mul_transpose {X' Y' : Type} [Fintype X'] [Fintype Y']
    [DecidableEq X'] [DecidableEq Y'] {V : Matrix X' X ℂ} {W : Matrix Y' Y ℂ} (hV : Vᴴ * V = 1)
    (hW : Wᴴ * W = 1) (M : Matrix X Y ℂ) : traceNorm (V * M * Wᵀ) = traceNorm M := by
  obtain ⟨cV, cV'⟩ := isContraction_of_isometry hV
  obtain ⟨cW, cW'⟩ := isContraction_of_isometry hW
  refine le_antisymm ((traceNorm_mul_contraction_le cW.transpose _).trans
    (traceNorm_contraction_mul_le cV M)) ?_
  have h : M = Vᴴ * (V * M * Wᵀ) * Wᴴᵀ := by
    rw [show Vᴴ * (V * M * Wᵀ) * Wᴴᵀ = (Vᴴ * V) * M * (Wᵀ * Wᴴᵀ) by
      simp only [Matrix.mul_assoc], hV, ← transpose_mul, hW, transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  conv_lhs => rw [h]
  exact (traceNorm_mul_contraction_le cW'.transpose _).trans (traceNorm_contraction_mul_le cV' _)

/-- **Local isometries** preserve the nuclear norm of the coefficient matrix and the pure-state
logarithmic negativity. -/
theorem localIsometry_general {X' Y' : Type} [Fintype X'] [Fintype Y'] [DecidableEq X']
    [DecidableEq Y'] {V : Matrix X' X ℂ} {W : Matrix Y' Y ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (ψ : X × Y → ℂ) :
    traceNorm (coeffMatrix ((V ⊗ₖ W) *ᵥ ψ)) = traceNorm (coeffMatrix ψ) ∧
      logNegativity (vecMulVec ((V ⊗ₖ W) *ᵥ ψ) (star ((V ⊗ₖ W) *ᵥ ψ))) =
        logNegativity (vecMulVec ψ (star ψ)) := by
  have h : traceNorm (coeffMatrix ((V ⊗ₖ W) *ᵥ ψ)) = traceNorm (coeffMatrix ψ) := by
    rw [coeffMatrix_kron_mulVec, traceNorm_isometry_mul_transpose hV hW]
  exact ⟨h, by rw [logNegativity_vecMulVec_star, logNegativity_vecMulVec_star, h]⟩

end E36
