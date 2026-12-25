module

public import E36.MoreCapacity

/-!
# E36, more: the diamond norm of `Q_{U,V}` (Theorem 1)

`Q_{K,L}(Z) = Γ_Y(K Γ_Y(Z) L†)` with `K = U ⊗ 1`, `L = V ⊗ 1` is `Q_{U,V} ⊗ id_{A'B'}` with the
tensor factors regrouped (`tensorId_qMap_regroup`, the paper's Eq. (Qextension)), proved entry by
entry. The crossed-cut bounds of `E36.Crossed`, for the left factor `K` and, by adjoints, for the
right factor `L†`, give `‖Q_{K,L}(Z)‖₁ ≤ κ₁(U) κ₁(V) ‖Z‖₁` for every `Z` and all ancillas, hence for
`Q_{U,V} ⊗ id_R` with any reference `R`, assigned to Alice (`traceNorm_tensorId_qMap_le`). This
replaces the paper's second, complex-conjugated copy of the gate. Conversely
`‖Γ_Y(|x⟩⟨y|)‖₁ = ‖M_x‖₁ ‖M_y‖₁` (Eq. (rankone)) and `Q_{K,L}(Γ_Y(|x⟩⟨y|)) = Γ_Y(|Kx⟩⟨Ly|)`, so
optimal product vectors for `U` and for `V` give a rank-one product operator of unit trace norm on
which the bound is attained (`traceNorm_tensorId_rankOne`). Together: `‖Q_{U,V}‖_◇ = κ₁(U) κ₁(V)`
(`diamondNorm_qMap`).
-/

open Matrix
open scoped ComplexOrder Kronecker

@[expose] public noncomputable section

namespace E36

/-! ### Entries of `K G` and `G L†` -/

/-- An entry of `K G` with `K = U ⊗ 1`. -/
theorem withAncillas_mul_apply {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A']
    [Fintype B'] [DecidableEq A'] [DecidableEq B'] (U : Matrix (A × B) (A × B) ℂ)
    (G : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) (i j : (A × A') × (B × B')) :
    (withAncillas U A' B' * G) i j =
      ∑ p : A × B, U (i.1.1, i.2.1) p * G ((p.1, i.1.2), (p.2, i.2.2)) j :=
  withAncillas_mulVec U (fun r => G r j) i.1 i.2

/-- An entry of `G L†` with `L = V ⊗ 1`. -/
theorem mul_withAncillas_conjTranspose_apply {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B'] (V : Matrix (A × B) (A × B) ℂ)
    (G : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) (i j : (A × A') × (B × B')) :
    (G * (withAncillas V A' B')ᴴ) i j =
      ∑ q : A × B, G i ((q.1, j.1.2), (q.2, j.2.2)) * star (V (j.1.1, j.2.1) q) := by
  have h := withAncillas_mulVec V (fun r => star (G i r)) j.1 j.2
  have h1 : (G * (withAncillas V A' B')ᴴ) i j =
      star ((withAncillas V A' B' *ᵥ fun r => star (G i r)) (j.1, j.2)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, star_sum, star_mul',
      star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]

/-- The partial transpose is an involution. -/
theorem partialTranspose_partialTranspose {X Y : Type*} (Z : Matrix (X × Y) (X × Y) ℂ) :
    partialTranspose (partialTranspose Z) = Z := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rfl

/-! ### Eq. (Qextension) -/

/-- **Eq. (Qextension)**: `Q_{K,L} = Q_{U,V} ⊗ id_{A'B'}`, with the factors regrouped. -/
theorem tensorId_qMap_regroup {A B : Type*} [Fintype A] [Fintype B] (U V : Matrix (A × B) (A × B) ℂ)
    (A' B' : Type*) [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    tensorId (qMap U V) (A' × B') (Z.submatrix (regroup A B A' B') (regroup A B A' B')) =
      (qAnc U V A' B' Z).submatrix (regroup A B A' B') (regroup A B A' B') := by
  ext ⟨⟨a, b⟩, a', b'⟩ ⟨⟨c, d⟩, c', d'⟩
  simp only [submatrix_apply, qAnc]
  rw [show regroup A B A' B' ((a, b), (a', b')) = ((a, a'), (b, b')) from rfl,
    show regroup A B A' B' ((c, d), (c', d')) = ((c, c'), (d, d')) from rfl]
  simp only [partialTranspose, of_apply]
  rw [mul_withAncillas_conjTranspose_apply]
  simp only [withAncillas_mul_apply, of_apply]
  rfl

/-- Relabelling the reference system commutes with `Φ ⊗ id`. -/
theorem tensorId_submatrix {N R R' : Type*} (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (e : R' ≃ R)
    (Z : Matrix (N × R) (N × R) ℂ) :
    tensorId Φ R' (Z.submatrix ((Equiv.refl N).prodCongr e) ((Equiv.refl N).prodCongr e)) =
      (tensorId Φ R Z).submatrix ((Equiv.refl N).prodCongr e) ((Equiv.refl N).prodCongr e) := by
  ext p q
  rfl

/-! ### The upper bound -/

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Product bounds `κ` for `U` and `κ'` for `V` give `‖Q_{K,L}(Z)‖₁ ≤ κ κ' ‖Z‖₁`. -/
theorem traceNorm_qAnc_le {U V : Matrix (A × B) (A × B) ℂ} {κ κ' : ℝ} (hU : ProductBound U κ)
    (hV : ProductBound V κ') (hκ' : 0 ≤ κ') (A' B' : Type) [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    traceNorm (qAnc U V A' B' Z) ≤ κ * κ' * traceNorm Z :=
  calc traceNorm (qAnc U V A' B' Z)
      ≤ κ' * traceNorm (partialTranspose (withAncillas U A' B' * partialTranspose Z)) :=
        hV.traceNorm_mul_conjTranspose_le _
    _ ≤ κ' * (κ * traceNorm (partialTranspose (partialTranspose Z))) :=
        mul_le_mul_of_nonneg_left (hU.traceNorm_mul_le _) hκ'
    _ = κ * κ' * traceNorm Z := by rw [partialTranspose_partialTranspose]; ring

/-- The same bound for `Q_{U,V} ⊗ id_R` with any reference system `R`. -/
theorem traceNorm_tensorId_qMap_le {U V : Matrix (A × B) (A × B) ℂ} {κ κ' : ℝ}
    (hU : ProductBound U κ) (hV : ProductBound V κ') (hκ' : 0 ≤ κ') (R : Type) [Fintype R]
    [DecidableEq R] (Z : Matrix ((A × B) × R) ((A × B) × R) ℂ) :
    traceNorm (tensorId (qMap U V) R Z) ≤ κ * κ' * traceNorm Z := by
  let f := Equiv.prodPUnit.{0, 0} R
  let g := (Equiv.refl (A × B)).prodCongr f
  let Z₁ := Z.submatrix g g
  let Z₂ := Z₁.submatrix (regroup A B R PUnit).symm (regroup A B R PUnit).symm
  have hZ₂ : Z₂.submatrix (regroup A B R PUnit) (regroup A B R PUnit) = Z₁ := by
    simp only [Z₂, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have h1 : traceNorm (tensorId (qMap U V) R Z) =
      traceNorm (tensorId (qMap U V) (R × PUnit) Z₁) := by
    rw [tensorId_submatrix, traceNorm_submatrix_equiv]
  have h2 : traceNorm Z₂ = traceNorm Z := by
    simp only [Z₂, Z₁, traceNorm_submatrix_equiv]
  rw [h1, ← hZ₂, tensorId_qMap_regroup, traceNorm_submatrix_equiv, ← h2]
  exact traceNorm_qAnc_le hU hV hκ' R PUnit Z₂

/-! ### Rank-one operators: Eq. (rankone) and the lower bound -/

/-- Up to the order of the columns, `Γ_Y(|x⟩⟨y|)` is `M_x ⊗ M_yᴴ`. -/
theorem partialTranspose_vecMulVec {X Y : Type*} (x y : X × Y → ℂ) :
    partialTranspose (vecMulVec x (star y)) =
      (coeffMatrix x ⊗ₖ (coeffMatrix y)ᴴ).submatrix (Equiv.refl (X × Y)) (Equiv.prodComm X Y) := by
  ext ⟨x1, y1⟩ ⟨x2, y2⟩
  rfl

/-- **Eq. (rankone)**: `‖Γ_Y(|x⟩⟨y|)‖₁ = ‖M_x‖₁ ‖M_y‖₁`. -/
theorem traceNorm_partialTranspose_vecMulVec {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (x y : X × Y → ℂ) :
    traceNorm (partialTranspose (vecMulVec x (star y))) =
      traceNorm (coeffMatrix x) * traceNorm (coeffMatrix y) := by
  rw [partialTranspose_vecMulVec, traceNorm_submatrix_equiv, traceNorm_kronecker,
    traceNorm_conjTranspose]

/-- `Γ_Y(|a ⊗ b⟩⟨c ⊗ d|)` is the rank-one product operator `|a⟩⟨c| ⊗ |d̄⟩⟨b̄|`. -/
theorem partialTranspose_rankOne_product {X Y : Type*} (a c : X → ℂ) (b d : Y → ℂ) :
    partialTranspose (vecMulVec (fun p : X × Y => a p.1 * b p.2) (star fun p => c p.1 * d p.2)) =
      vecMulVec a (star c) ⊗ₖ vecMulVec (star d) (star (star b)) := by
  ext ⟨x1, y1⟩ ⟨x2, y2⟩
  simp only [partialTranspose, of_apply, vecMulVec_apply, kroneckerMap_apply, Pi.star_apply,
    star_mul', star_star]
  ring

omit [DecidableEq A] [DecidableEq B] in
/-- The coefficient matrix of `(U ⊗ 1)(a ⊗ b)`. -/
theorem coeffMatrix_withAncillas_mulVec (U : Matrix (A × B) (A × B) ℂ) {E F : Type} [Fintype E]
    [Fintype F] [DecidableEq E] [DecidableEq F] (a : A × E → ℂ) (b : B × F → ℂ) :
    coeffMatrix (withAncillas U E F *ᵥ fun p => a p.1 * b p.2) = gate U (vecMulVec a b) :=
  (inducedMap_vecMulVec _ a b).symm.trans (inducedMap_withAncillas U _)

omit [DecidableEq A] [DecidableEq B] in
/-- `Q_{K,L}(Γ_Y(|x⟩⟨y|)) = Γ_Y(|Kx⟩⟨Ly|)`. -/
theorem qAnc_rankOne (U V : Matrix (A × B) (A × B) ℂ) (A' B' : Type) [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] (x y : (A × A') × (B × B') → ℂ) :
    qAnc U V A' B' (partialTranspose (vecMulVec x (star y))) =
      partialTranspose (vecMulVec (withAncillas U A' B' *ᵥ x)
        (star (withAncillas V A' B' *ᵥ y))) := by
  rw [qAnc, partialTranspose_partialTranspose, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

/-- On `Z = Γ_Y(|a ⊗ b⟩⟨c ⊗ d|)`, with the reference `A'B'`, `‖(Q_{U,V} ⊗ id)(Z)‖₁` is the product
of the output trace norms of the two product vectors. -/
theorem traceNorm_tensorId_rankOne (U V : Matrix (A × B) (A × B) ℂ) {A' B' : Type} [Fintype A']
    [Fintype B'] [DecidableEq A'] [DecidableEq B'] (a c : A × A' → ℂ) (b d : B × B' → ℂ) :
    traceNorm (tensorId (qMap U V) (A' × B')
      ((partialTranspose (vecMulVec (fun p => a p.1 * b p.2)
        (star fun p => c p.1 * d p.2))).submatrix (regroup A B A' B') (regroup A B A' B'))) =
      traceNorm (gate U (vecMulVec a b)) * traceNorm (gate V (vecMulVec c d)) := by
  rw [tensorId_qMap_regroup, traceNorm_submatrix_equiv, qAnc_rankOne,
    traceNorm_partialTranspose_vecMulVec, coeffMatrix_withAncillas_mulVec,
    coeffMatrix_withAncillas_mulVec]

/-- `Γ_Y(|a ⊗ b⟩⟨c ⊗ d|)` has trace norm one for unit vectors. -/
theorem traceNorm_partialTranspose_rankOne_unit {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {a c : X → ℂ} {b d : Y → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1)
    (hb : ∑ j, ‖b j‖ ^ 2 = 1) (hc : ∑ i, ‖c i‖ ^ 2 = 1) (hd : ∑ j, ‖d j‖ ^ 2 = 1) :
    traceNorm (partialTranspose
      (vecMulVec (fun p : X × Y => a p.1 * b p.2) (star fun p => c p.1 * d p.2))) = 1 := by
  rw [traceNorm_partialTranspose_vecMulVec]
  change traceNorm (vecMulVec a b) * traceNorm (vecMulVec c d) = 1
  rw [traceNorm_vecMulVec_unit ha hb, traceNorm_vecMulVec_unit hc hd, one_mul]

/-! ### Theorem 1 -/

variable [Nonempty A] [Nonempty B]

/-- The quotients of `Q_{U,V} ⊗ id_m` are bounded by `κ₁(U) κ₁(V)`. -/
theorem traceRatios_le (U V : Matrix (A × B) (A × B) ℂ) (R : Type) [Fintype R] [DecidableEq R] :
    ∀ r ∈ traceRatios (tensorId (qMap U V) R), r ≤ kappa1 U * kappa1 V := by
  rintro r ⟨Z, hZ, rfl⟩
  rw [div_le_iff₀ (traceNorm_pos hZ)]
  exact traceNorm_tensorId_qMap_le (productBound_kappa1 U) (productBound_kappa1 V)
    (kappa1_nonneg V) R Z

/-- **Theorem 1**: the suprema defining `‖Q_{U,V}‖_◇` are over sets bounded above, and
`‖Q_{U,V}‖_◇ = κ₁(U) κ₁(V)`. -/
theorem diamondNorm_qMap (U V : Matrix (A × B) (A × B) ℂ) :
    (BddAbove (Set.range fun m : ℕ => inducedTraceNorm (tensorId (qMap U V) (Fin (m + 1)))) ∧
      ∀ m : ℕ, BddAbove (traceRatios (tensorId (qMap U V) (Fin (m + 1))))) ∧
    diamondNorm (qMap U V) = kappa1 U * kappa1 V := by
  have hk : 0 ≤ kappa1 U * kappa1 V := mul_nonneg (kappa1_nonneg U) (kappa1_nonneg V)
  have hle : ∀ m : ℕ, inducedTraceNorm (tensorId (qMap U V) (Fin (m + 1))) ≤ kappa1 U * kappa1 V :=
    fun m => Real.sSup_le (traceRatios_le U V _) hk
  have hbdd : BddAbove (Set.range fun m : ℕ =>
      inducedTraceNorm (tensorId (qMap U V) (Fin (m + 1)))) :=
    ⟨_, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  refine ⟨⟨hbdd, fun m => ⟨_, traceRatios_le U V _⟩⟩, le_antisymm (ciSup_le hle) ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_kappa1_attained U
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_kappa1_attained V
  set Z₀ := (partialTranspose (vecMulVec (fun p => a p.1 * b p.2)
    (star fun p => c p.1 * d p.2))).submatrix (regroup A B A B) (regroup A B A B) with hZ₀
  have hn : Fintype.card (A × B) = (Fintype.card (A × B) - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  let g := (Fintype.equivFinOfCardEq hn).symm
  let Z := Z₀.submatrix ((Equiv.refl (A × B)).prodCongr g) ((Equiv.refl (A × B)).prodCongr g)
  have hZ1 : traceNorm Z = 1 := by
    simp only [Z, Z₀, traceNorm_submatrix_equiv]
    exact traceNorm_partialTranspose_rankOne_unit ha hb hc hd
  have hZ : Z ≠ 0 := by
    intro h0
    rw [h0, traceNorm_zero] at hZ1
    exact zero_ne_one hZ1
  have hval : traceNorm (tensorId (qMap U V) (Fin (Fintype.card (A × B) - 1 + 1)) Z) =
      kappa1 U * kappa1 V := by
    simp only [Z]
    rw [tensorId_submatrix, traceNorm_submatrix_equiv, hZ₀, traceNorm_tensorId_rankOne, hab, hcd]
  refine le_ciSup_of_le hbdd (Fintype.card (A × B) - 1) (le_csSup ⟨_, traceRatios_le U V _⟩ ?_)
  exact ⟨Z, hZ, by rw [hval, hZ1, div_one]⟩

end E36
