module

public import E36.MoreSDPAux

/-!
# E36, more: the semidefinite program for the capacity (the paper's Appendix C)

Let `Φ = Q_{U,U}`, `J = (Φ ⊗ id_R)(Ω)` its Choi matrix and `H = R = A × B`. For any `R₀` and `F`,
`Tr(J (1 ⊗ R₀) F (1 ⊗ R₀)ᴴ) = Tr(F X)` with `X = (Φ ⊗ id)(|ψ⟩⟨ψ|)` and `ψ(h, r) = conj R₀(h, r)`
(`trace_choi_mul_conj`), and `‖ψ‖² = Tr(R₀ R₀ᴴ)`.

Upper bound. For a feasible `(W, τ)` and `0 < ε < 1`, `τ_ε = (ε/D) 1 + (1 - ε) τ` is positive
definite, so `τ_ε = R₀ R₀ᴴ` with `R₀` invertible, and `(1 - ε) W` is feasible for `τ_ε`. Then
`F = (1 ⊗ R₀⁻¹) (1 - ε) W (1 ⊗ R₀⁻¹)ᴴ` is Hermitian with `-1 ≤ F ≤ 1`, hence a contraction, and
`(1 - ε) Re Tr(J W) = Re Tr(F X) ≤ ‖X‖₁ ≤ κ₁(U)²` (`sdp_value_le`). Letting `ε → 0` gives the bound
without inverting `τ` on its kernel.

Attainment. For an optimal product vector, `Z = Γ_Y(σ⋆)` regrouped is `|ψ⟩⟨ψ|`; take `R₀` with
`conj R₀ = ψ`, `τ = R₀ R₀ᴴ`, `F = 1 - 2P` with `P` the projector on the negative part of `X` from
`exists_effect`, and `W = (1 ⊗ R₀) F (1 ⊗ R₀)ᴴ`: then `Re Tr(J W) = ‖X‖₁ = κ₁(U)²`
(`sdp_value_attained`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- `Tr(J (1 ⊗ R₀) F (1 ⊗ R₀)ᴴ) = Tr(F (Φ ⊗ id)(|ψ⟩⟨ψ|))` with `ψ = conj R₀`. -/
theorem trace_choi_mul_conj (U : Matrix (A × B) (A × B) ℂ) (R₀ : Matrix (A × B) (A × B) ℂ)
    (F : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ) :
    (choi (qMap U U) * (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀) * F *
      ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀)ᴴ)).trace =
      (F * tensorId (qMap U U) (A × B)
        (vecMulVec (fun p => star (R₀ p.1 p.2)) (star fun p => star (R₀ p.1 p.2)))).trace := by
  rw [← kron_omega_kron, tensorId_kron_mul, one_kron_conjTranspose]
  unfold choi
  rw [show tensorId (qMap U U) (A × B) (omegaOp (A × B)) *
      (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀) * F * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀ᴴ)) =
      (tensorId (qMap U U) (A × B) (omegaOp (A × B)) * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀) *
        F) * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀ᴴ) by simp only [Matrix.mul_assoc]]
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]

/-- The norm of the vector `conj R₀` is `Tr(R₀ R₀ᴴ)`. -/
theorem trace_mul_conjTranspose_eq {n : Type*} [Fintype n] (R₀ : Matrix n n ℂ) :
    (R₀ * R₀ᴴ).trace = ((∑ p : n × n, ‖star (R₀ p.1 p.2)‖ ^ 2 : ℝ) : ℂ) := by
  simp [trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Fintype.sum_prod_type]

variable [Nonempty A] [Nonempty B]

/-- If `F` is a contraction and `Tr(R₀ R₀ᴴ) = 1`, then `|Tr(J (1 ⊗ R₀) F (1 ⊗ R₀)ᴴ)| ≤ κ₁(U)²`. -/
theorem norm_trace_choi_mul_le (U : Matrix (A × B) (A × B) ℂ) {R₀ : Matrix (A × B) (A × B) ℂ}
    {F : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ} (hF : IsContraction F)
    (hR : (R₀ * R₀ᴴ).trace = 1) :
    ‖(choi (qMap U U) * (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀) * F *
      ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀)ᴴ)).trace‖ ≤ kappa1 U ^ 2 := by
  rw [trace_choi_mul_conj]
  refine (norm_trace_mul_le hF _).trans ?_
  have hψ : ∑ p : (A × B) × (A × B), ‖star (R₀ p.1 p.2)‖ ^ 2 = 1 := by
    rw [trace_mul_conjTranspose_eq] at hR
    exact_mod_cast hR
  have h1 : traceNorm (vecMulVec (fun p : (A × B) × (A × B) => star (R₀ p.1 p.2))
      (star fun p : (A × B) × (A × B) => star (R₀ p.1 p.2))) = 1 := by
    refine traceNorm_vecMulVec_unit hψ ?_
    simpa only [Pi.star_apply, norm_star] using hψ
  have h2 := traceNorm_tensorId_qMap_le (productBound_kappa1 U) (productBound_kappa1 U)
    (kappa1_nonneg U) (A × B)
    (vecMulVec (fun p : (A × B) × (A × B) => star (R₀ p.1 p.2))
      (star fun p : (A × B) × (A × B) => star (R₀ p.1 p.2)))
  rw [h1, mul_one] at h2
  rw [sq]
  exact h2

/-- Every feasible point of the semidefinite program has objective at most `κ₁(U)²`. -/
theorem sdp_value_le (U : Matrix (A × B) (A × B) ℂ)
    {W : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ} {τ : Matrix (A × B) (A × B) ℂ}
    (h : SdpFeasible W τ) : (choi (qMap U U) * W).trace.re ≤ kappa1 U ^ 2 := by
  obtain ⟨hτ, htr, hW, hlo, hhi⟩ := h
  have hD : (0 : ℝ) < Fintype.card (A × B) := Nat.cast_pos.2 Fintype.card_pos
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (1 - ε) * (choi (qMap U U) * W).trace.re ≤ kappa1 U ^ 2 := by
    intro ε hε0 hε1
    set c : ℂ := ((ε / Fintype.card (A × B) : ℝ) : ℂ) with hc
    set d : ℂ := ((1 - ε : ℝ) : ℂ) with hd
    have hc0 : 0 < c := Complex.zero_lt_real.2 (div_pos hε0 hD)
    have hd0 : 0 ≤ d := Complex.zero_le_real.2 (by linarith)
    set τε : Matrix (A × B) (A × B) ℂ := c • 1 + d • τ with hτε
    have hτεp : τε.PosDef := (PosDef.one.smul hc0).add_posSemidef (hτ.smul hd0)
    obtain ⟨R₀, Rinv, hRR, hRi, hiR⟩ := exists_factor_of_posDef hτεp
    have htrε : (R₀ * R₀ᴴ).trace = 1 := by
      rw [hRR, hτε, trace_add, trace_smul, trace_smul, trace_one, htr, hc, hd, smul_eq_mul,
        smul_eq_mul, mul_one]
      push_cast
      field_simp
      ring
    set P := (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀ with hP
    set Pinv := (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Rinv with hPinv
    set W' := d • W with hW'
    set F := Pinv * W' * Pinvᴴ with hF
    have hPP : P * Pinv = 1 := by rw [hP, hPinv, one_kron_mul_one_kron, hRi, one_kronecker_one]
    have hPiP : Pinv * P = 1 := by rw [hP, hPinv, one_kron_mul_one_kron, hiR, one_kronecker_one]
    have hWF : P * F * Pᴴ = W' := by
      rw [hF, show P * (Pinv * W' * Pinvᴴ) * Pᴴ = (P * Pinv) * W' * (P * Pinv)ᴴ by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc], hPP, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
    have hW'h : W'.IsHermitian := by
      change (d • W)ᴴ = d • W
      rw [conjTranspose_smul, hW.eq, hd, Complex.star_def, Complex.conj_ofReal]
    have hFh : F.IsHermitian := by
      change (Pinv * W' * Pinvᴴ)ᴴ = Pinv * W' * Pinvᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hW'h.eq,
        Matrix.mul_assoc]
    have hId : Pinv * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε) * Pinvᴴ = 1 := by
      rw [← hRR, ← one_kron_mul_one_kron, ← one_kron_conjTranspose, ← hP,
        show Pinv * (P * Pᴴ) * Pinvᴴ = (Pinv * P) * (Pinv * P)ᴴ by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc], hPiP, conjTranspose_one,
        Matrix.one_mul]
    have hkτ : (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε =
        c • 1 + d • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τ) := by
      rw [hτε, kronecker_add, kronecker_smul, kronecker_smul, one_kronecker_one]
    have hs1 : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε - W').PosSemidef := by
      rw [hkτ, hW', show c • (1 : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ) +
          d • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τ) - d • W =
          c • 1 + d • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τ - W) by rw [smul_sub]; abel]
      exact (PosSemidef.one.smul hc0.le).add (hhi.smul hd0)
    have hs2 : (W' + (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε).PosSemidef := by
      rw [hkτ, hW', show d • W + (c • (1 : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ) +
          d • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τ)) =
          c • 1 + d • (W + (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τ) by rw [smul_add]; abel]
      exact (PosSemidef.one.smul hc0.le).add (hlo.smul hd0)
    have h1 : (1 - F).PosSemidef := by
      have e : 1 - F = Pinv * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε - W') * Pinvᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hId]
      rw [e]
      exact hs1.mul_mul_conjTranspose_same Pinv
    have h2 : (1 + F).PosSemidef := by
      have e : 1 + F = Pinv * (W' + (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ τε) * Pinvᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, hId, add_comm]
      rw [e]
      exact hs2.mul_mul_conjTranspose_same Pinv
    have hb := norm_trace_choi_mul_le U (isContraction_of_hermitian hFh h1 h2) htrε
    rw [← hP, hWF] at hb
    have e : (choi (qMap U U) * W').trace.re = (1 - ε) * (choi (qMap U U) * W).trace.re := by
      rw [hW', Matrix.mul_smul, trace_smul, smul_eq_mul, hd, Complex.re_ofReal_mul]
    rw [← e]
    exact (Complex.re_le_norm _).trans hb
  by_contra hcon
  rw [not_le] at hcon
  have hk := sq_nonneg (kappa1 U)
  set r := (choi (qMap U U) * W).trace.re with hr
  have hr0 : 0 < r := by linarith
  have h1 := key ((r - kappa1 U ^ 2) / (2 * r)) (div_pos (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith)
  have e : (1 - (r - kappa1 U ^ 2) / (2 * r)) * r = (r + kappa1 U ^ 2) / 2 := by
    field_simp
    ring
  rw [e] at h1
  linarith

/-- The value `κ₁(U)²` is attained at a feasible point. -/
theorem sdp_value_attained (U : Matrix (A × B) (A × B) ℂ) :
    kappa1 U ^ 2 ∈ sdpValues (qMap U U) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
  set ψ : (A × B) × (A × B) → ℂ := fun p => a (p.1.1, p.2.1) * star (b (p.1.2, p.2.2)) with hψ
  have hZ : (partialTranspose (vecMulVec (fun p => a p.1 * b p.2)
      (star fun p => a p.1 * b p.2))).submatrix (regroup A B A B) (regroup A B A B) =
      vecMulVec ψ (star ψ) := by
    ext ⟨⟨h1, h2⟩, r1, r2⟩ ⟨⟨h1', h2'⟩, r1', r2'⟩
    change partialTranspose (vecMulVec (fun p => a p.1 * b p.2) (star fun p => a p.1 * b p.2))
      ((h1, r1), (h2, r2)) ((h1', r1'), (h2', r2')) = _
    simp only [hψ, partialTranspose, of_apply, vecMulVec_apply, Pi.star_apply, star_mul',
      star_star]
    ring
  have hX1 : traceNorm (tensorId (qMap U U) (A × B) (vecMulVec ψ (star ψ))) = kappa1 U ^ 2 := by
    rw [← hZ, traceNorm_tensorId_rankOne, hab, sq]
  have hψ1 : traceNorm (vecMulVec ψ (star ψ)) = 1 := by
    rw [← hZ, traceNorm_submatrix_equiv]
    exact traceNorm_partialTranspose_rankOne_unit ha hb ha hb
  set R₀ : Matrix (A × B) (A × B) ℂ := Matrix.of fun h r => star (ψ (h, r)) with hR₀
  have hψR : (fun p : (A × B) × (A × B) => star (R₀ p.1 p.2)) = ψ := by
    funext p
    simp [hR₀]
  set X := tensorId (qMap U U) (A × B) (vecMulVec ψ (star ψ)) with hXdef
  have hXh : X.IsHermitian := by
    change (tensorId (qMap U U) (A × B) (vecMulVec ψ (star ψ)))ᴴ = _
    rw [tensorId_conjTranspose _ (qMap_conjTranspose U), conjTranspose_vecMulVec, star_star]
  obtain ⟨P, hP, hP1, hPX⟩ := exists_effect hXh
  set F : Matrix ((A × B) × (A × B)) ((A × B) × (A × B)) ℂ := 1 - (2 : ℂ) • P with hF
  set Q := (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ R₀ with hQ
  have hQQ : Q * Qᴴ = (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ (R₀ * R₀ᴴ) := by
    rw [hQ, one_kron_conjTranspose, one_kron_mul_one_kron]
  have h2 : (0 : ℂ) ≤ 2 := by norm_num
  refine ⟨Q * F * Qᴴ, R₀ * R₀ᴴ, ⟨posSemidef_self_mul_conjTranspose R₀, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hs : ∑ p, ‖ψ p‖ ^ 2 = 1 := by
      rw [traceNorm_vecMulVec] at hψ1
      simp only [Pi.star_apply, norm_star] at hψ1
      rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hψ1
    have e : ∀ p : (A × B) × (A × B), star (R₀ p.1 p.2) = ψ p := fun p => congrFun hψR p
    rw [trace_mul_conjTranspose_eq]
    simp only [e, hs, Complex.ofReal_one]
  · change (Q * F * Qᴴ)ᴴ = Q * F * Qᴴ
    have hFh : Fᴴ = F := by
      rw [hF, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP.isHermitian.eq]
      norm_num
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hFh, Matrix.mul_assoc]
  · have e : Q * F * Qᴴ + (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ (R₀ * R₀ᴴ) =
        Q * ((2 : ℂ) • (1 - P)) * Qᴴ := by
      rw [← hQQ, hF, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one]
      module
    rw [e]
    exact (hP1.smul h2).mul_mul_conjTranspose_same Q
  · have e : (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ (R₀ * R₀ᴴ) - Q * F * Qᴴ =
        Q * ((2 : ℂ) • P) * Qᴴ := by
      rw [← hQQ, hF, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul]
      abel
    rw [e]
    exact (hP.smul h2).mul_mul_conjTranspose_same Q
  · rw [hQ, trace_choi_mul_conj, hψR, ← hXdef, hF, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      Matrix.smul_mul, trace_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re, hPX, hX1]
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    rw [h2re, h2im]
    ring

end E36
