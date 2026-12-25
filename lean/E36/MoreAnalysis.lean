module

public import E36.Main
public import E36.DefsMore

/-!
# E36, more: analytic facts about the trace norm

A nonzero matrix has positive trace norm (the Frobenius norm is at most the trace norm). The entries
of a contraction have modulus at most one, so duality with contractions bounds the trace norm by
the sum of the moduli of the entries; with the triangle inequality this makes the trace norm a
continuous function of the matrix. The unit spheres `∑ ‖a i‖² = 1` are compact. These facts give
the maxima over product vectors used for Lemma 1 and for `κ₁`.
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A nonzero matrix has positive trace norm. -/
theorem traceNorm_pos {M : Matrix m n ℂ} (h : M ≠ 0) : 0 < traceNorm M := by
  rcases (traceNorm_nonneg M).eq_or_lt with h0 | h0
  · refine absurd ?_ h
    have hs := sum_norm_sq_le_traceNorm_sq M
    rw [← h0] at hs
    ext i j
    have hij : ‖M i j‖ ^ 2 ≤ 0 :=
      calc ‖M i j‖ ^ 2 ≤ ∑ j', ‖M i j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
        _ ≤ ∑ i', ∑ j', ‖M i' j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun i' => ∑ j', ‖M i' j'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ 0 := by simpa using hs
    have h1 : ‖M i j‖ = 0 := by nlinarith [norm_nonneg (M i j)]
    simpa using h1
  · exact h0

/-- The rank-one matrix of two unit vectors has trace norm one. -/
theorem traceNorm_vecMulVec_unit {a : m → ℂ} {b : n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1)
    (hb : ∑ j, ‖b j‖ ^ 2 = 1) : traceNorm (vecMulVec a b) = 1 := by
  rw [traceNorm_vecMulVec, ha, hb, Real.sqrt_one, one_mul]

/-- The rank-one matrix of two unit vectors is not zero. -/
theorem vecMulVec_ne_zero_of_unit {a : m → ℂ} {b : n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1)
    (hb : ∑ j, ‖b j‖ ^ 2 = 1) : vecMulVec a b ≠ 0 := by
  intro h
  have h1 := traceNorm_vecMulVec_unit ha hb
  rw [h, traceNorm_zero] at h1
  exact zero_ne_one h1

/-- The entries of a contraction have modulus at most one. -/
theorem IsContraction.norm_apply_le {W : Matrix m n ℂ} (hW : IsContraction W) (i : m) (j : n) :
    ‖W i j‖ ≤ 1 := by
  have h := hW.sum_norm_sq_mulVec_le (Pi.single j 1)
  rw [sum_norm_sq_single] at h
  have h1 : (W *ᵥ Pi.single j 1) i = W i j := by simp [mulVec_single]
  have h2 : ‖W i j‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact (Finset.single_le_sum (f := fun k => ‖(W *ᵥ Pi.single j 1) k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  nlinarith [norm_nonneg (W i j)]

/-- The trace norm is at most the sum of the moduli of the entries. -/
theorem traceNorm_le_sum_norm (M : Matrix m n ℂ) : traceNorm M ≤ ∑ i, ∑ j, ‖M i j‖ := by
  obtain ⟨W, hW, h⟩ := exists_contraction_trace_eq M
  have h1 : traceNorm M = ‖(W * M).trace‖ := by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg M)]
  rw [h1, Finset.sum_comm]
  calc ‖(W * M).trace‖ ≤ ∑ j, ‖(W * M) j j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖M i j‖ := Finset.sum_le_sum fun j _ => by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hW.norm_apply_le j i)

/-- The trace norm of `-M` is that of `M`. -/
theorem traceNorm_neg (M : Matrix m n ℂ) : traceNorm (-M) = traceNorm M := by
  rw [← neg_one_smul ℂ M, traceNorm_smul, norm_neg, norm_one, one_mul]

/-- The reverse triangle inequality. -/
theorem abs_traceNorm_sub_le (M N : Matrix m n ℂ) :
    |traceNorm M - traceNorm N| ≤ traceNorm (M - N) := by
  rw [abs_sub_le_iff]
  have h1 := traceNorm_add_le (M - N) N
  have h2 := traceNorm_add_le (N - M) M
  rw [sub_add_cancel] at h1 h2
  rw [← neg_sub, traceNorm_neg] at h2
  constructor <;> linarith

/-- The trace norm is continuous. -/
theorem continuous_traceNorm : Continuous (traceNorm : Matrix m n ℂ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hg : Continuous fun M : Matrix m n ℂ => ∑ i, ∑ j, ‖M i j - M₀ i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem i j).sub continuous_const).norm
  have ht : Filter.Tendsto (fun M : Matrix m n ℂ => ∑ i, ∑ j, ‖M i j - M₀ i j‖) (nhds M₀)
      (nhds 0) := by
    simpa using hg.tendsto M₀
  refine squeeze_zero (fun _ => dist_nonneg) (fun M => ?_) ht
  rw [Real.dist_eq]
  exact (abs_traceNorm_sub_le M M₀).trans ((traceNorm_le_sum_norm _).trans_eq (by simp))

/-- The unit sphere `∑ ‖a i‖² = 1` is compact. -/
theorem isCompact_unitVectors (ι : Type*) [Fintype ι] :
    IsCompact {a : ι → ℂ | ∑ i, ‖a i‖ ^ 2 = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun a ha => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : ‖a i‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans_eq ha
    nlinarith [norm_nonneg (a i)]

end E36
