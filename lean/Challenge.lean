module

public import Mathlib

/-!
# Challenge: resource independence of the log-negativity entangling capacity (OQM E36)

Campbell (arXiv:1007.1445) conjectured that, for every bipartite unitary `U`, prior entanglement
does not raise the entangling capacity of `U` measured by the logarithmic negativity: the capacity
assisted by prior entanglement, `E^D_LN(U)`, equals the capacity from separable inputs, `E_LN(U)`,
where both allow local ancillas of every finite dimension. The claimed solution is due to Brambilla
and Perinotti (arXiv:2612.17726v1, Theorem 2).

Version 2 of this package adds 28 theorems, the other results of their paper: the stabilized
distortion `κ₁(U)` and Lemma 1, the value `2 log₂ κ₁(U)` of the capacities and its attainment,
Theorem 1 and the diamond-norm identity, the tightness of Campbell's stabilized dual bound, the
semidefinite program, the corollaries of their Discussion, and five bridges between the
definitions and the physics. Their definitions follow those of version 1.

The definitions below are copied without change from `E36/Defs.lean`. This file adds the theorem
`E36.resourceIndependence` and the 28 theorems of version 2, each stated with `sorry`: each `sorry`
marks a statement to be proved and is not a proof. `Solution.lean` imports `E36/Main.lean`, which
proves the first theorem, and `E36/MainMore.lean`, which proves the other 28, and Comparator checks
that the statements, and the definitions they use, agree.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section

namespace E36

/-- The trace norm `‖M‖₁ = Tr √(Mᴴ M)`: the sum of the singular values of `M`, which are the square
roots of the eigenvalues of `Mᴴ M`. -/
def traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- The partial transpose on the second party: `⟨x, y| ρ^Γ |x', y'⟩ = ⟨x, y'| ρ |x', y⟩`. -/
def partialTranspose {X Y : Type*} (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- The logarithmic negativity `E_LN(ρ) = log₂ ‖ρ^Γ‖₁` across the cut `X : Y`. -/
def logNegativity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  Real.logb 2 (traceNorm (partialTranspose ρ))

/-- Density operators: positive semidefinite with trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The projector on the product vector `a ⊗ b`. -/
def productState {X Y : Type*} (a : X → ℂ) (b : Y → ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => (a p.1 * b p.2) * star (a q.1 * b q.2)

/-- The separable states of `X : Y`: the convex hull of the pure product states. -/
def Separable (X Y : Type*) [Fintype X] [Fintype Y] : Set (Matrix (X × Y) (X × Y) ℂ) :=
  convexHull ℝ {ρ | ∃ (a : X → ℂ) (b : Y → ℂ),
    ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧ ρ = productState a b}

variable {A B : Type*}

/-- `K = U ⊗ I_{A'B'}` for local ancillas `A'` and `B'`, arranged across the cut `AA' : BB'`. -/
def withAncillas (U : Matrix (A × B) (A × B) ℂ) (A' B' : Type*) [DecidableEq A'] [DecidableEq B'] :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then U (p.1.1, p.2.1) (q.1.1, q.2.1) else 0

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The values `E_LN(K σ K†)` over separable inputs `σ` with local ancillas of any finite
dimensions. -/
def separableValues (U : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ (a' b' : ℕ) (σ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ),
    σ ∈ Separable (A × Fin a') (B × Fin b') ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * σ * (withAncillas U (Fin a') (Fin b'))ᴴ)}

/-- The net gains `E_LN(K ρ K†) - E_LN(ρ)` over all density operators `ρ`, entangled or not, with
local ancillas of any finite dimensions. -/
def assistedGains (U : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ (a' b' : ℕ) (ρ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ),
    IsDensity ρ ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * ρ * (withAncillas U (Fin a') (Fin b'))ᴴ)
      - logNegativity ρ}

/-- The capacity from separable inputs, `E_LN(U)`. -/
def capacity (U : Matrix (A × B) (A × B) ℂ) : ℝ := sSup (separableValues U)

/-- The capacity assisted by prior entanglement, `E^D_LN(U)`. -/
def assistedCapacity (U : Matrix (A × B) (A × B) ℂ) : ℝ := sSup (assistedGains U)

/-- **OQM E36.** Campbell's conjecture: `E^D_LN(U) = E_LN(U)` for every bipartite unitary `U` of
every finite dimension. Both suprema are over nonempty sets that are bounded above, so they are
suprema in the usual sense. -/
def ResourceIndependence : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB →
    ∀ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ,
      ((separableValues U).Nonempty ∧ BddAbove (separableValues U)) ∧
      ((assistedGains U).Nonempty ∧ BddAbove (assistedGains U)) ∧
      assistedCapacity U = capacity U

/-! ## Version 2: the other results of Brambilla and Perinotti

Version 2 of this package states, below, everything else that Tommaso Brambilla and Paolo
Perinotti, "Prior Entanglement Cannot Enhance Logarithmic-Negativity Generation"
(arXiv:2612.17726v1, CC BY 4.0), prove, in their notation: the stabilized distortion `κ₁(U)`,
Lemma 1 and the unit ball of the atomic norm, the value `2 log₂ κ₁(U)` of the capacities and its
attainment, the diamond norm of `Γ_B ∘ Ad_U ∘ Γ_B` and the splitting of its reference system,
Theorem 1, the tightness of Campbell's stabilized dual bound, the semidefinite program, the
corollaries of the Discussion (including pure-state resource independence at all fixed ancillary
dimensions), and five bridges between the formal definitions and the physics (local unitaries,
local isometries, the local bases, the transpose convention, `‖Z‖_{S₁} = Tr √(Z† Z)`).
`E36/MainMore.lean` proves each `Prop` below.

Matrices are written in the standard product bases, as above: an operator on `H_A ⊗ H_B` is a
`Matrix (A × B) (A × B) ℂ`, and local ancillas `A'`, `B'` of dimensions `a'`, `b'` are `Fin a'`,
`Fin b'`. Section names refer to the paper's paragraphs ("Geometry of product vectors",
"Partially transposed two-sided multiplication", "Discussion") and appendices.

These definitions follow those of version 1, with the same text and in the same order in
`E36/Defs.lean` and in `Challenge.lean`, so that Lean elaborates them identically in both files.
This matters because Lean names an auxiliary proof inside a definition after the first definition
of the file that needs it, and Comparator compares these names.
-/

open scoped Kronecker

/-! ### Coefficient matrices, Lemma 1 and the stabilized distortion (Geometry of product vectors) -/

/-- The coefficient matrix `M_ψ` of a bipartite vector `ψ = ∑_{ij} M_{ij} |i⟩_X |j⟩_Y`. -/
def coeffMatrix {X Y : Type*} (ψ : X × Y → ℂ) : Matrix X Y ℂ := Matrix.of fun x y => ψ (x, y)

/-- The map `L_K` induced on coefficient matrices by an operator `K` on `X ⊗ Y`:
`L_K(M_ψ) = M_{Kψ}`. -/
def inducedMap {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix (X × Y) (X × Y) ℂ)
    (M : Matrix X Y ℂ) : Matrix X Y ℂ :=
  coeffMatrix (K *ᵥ fun p => M p.1 p.2)

/-- The quotients `‖L_K(M)‖_{S₁} / ‖M‖_{S₁}` over all nonzero `M`. -/
def nuclearRatios {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Matrix (X × Y) (X × Y) ℂ) : Set ℝ :=
  {r | ∃ M : Matrix X Y ℂ, M ≠ 0 ∧ r = traceNorm (inducedMap K M) / traceNorm M}

/-- The induced nuclear norm, Eq. (induced): "`‖L_K‖₁ := max_{M ≠ 0} ‖L_K(M)‖_{S₁}/‖M‖_{S₁}`".
It is defined as a supremum; `KappaMaximum` and `Lemma1` prove that it is a maximum. -/
def inducedNuclearNorm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  sSup (nuclearRatios K)

/-- The stabilized distortion, Eq. (kappa): "`κ₁(U) := sup_{A',B'} ‖L_{U ⊗ I_{A'B'}}‖₁`", the
supremum over local ancillas of all finite dimensions. "This definition also applies to arbitrary
linear operators `U` on `AB`." -/
def kappa1 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : ℝ :=
  ⨆ d : ℕ × ℕ, inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2))

/-- The values `‖M_{K(a ⊗ b)}‖_{S₁}` over normalized product vectors `a ⊗ b`. -/
def productValues {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Matrix (X × Y) (X × Y) ℂ) : Set ℝ :=
  {r | ∃ (a : X → ℂ) (b : Y → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
    r = traceNorm (coeffMatrix (K *ᵥ fun p => a p.1 * b p.2))}

/-- **Lemma 1** (p. 2): "For any linear `K` on `X ⊗ Y`,
`‖L_K‖₁ = max_{a⊗b ∈ A_{X:Y}} ‖M_{K(a⊗b)}‖_{S₁}`." Both maxima, in Eq. (induced) and in
Eq. (atomopt), are attained. -/
def Lemma1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
    IsGreatest (nuclearRatios K) (inducedNuclearNorm K) ∧
      IsGreatest (productValues K) (inducedNuclearNorm K)

/-- The costs `∑_j |c_j|` of the decompositions `ψ = ∑_j c_j a_j ⊗ b_j` with unit vectors
`a_j`, `b_j`. -/
def atomicCosts {X Y : Type*} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ) : Set ℝ :=
  {c | ∃ (k : ℕ) (coef : Fin k → ℂ) (a : Fin k → X → ℂ) (b : Fin k → Y → ℂ),
    (∀ j, ∑ i, ‖a j i‖ ^ 2 = 1) ∧ (∀ j, ∑ i, ‖b j i‖ ^ 2 = 1) ∧
    ψ = ∑ j, coef j • (fun p : X × Y => a j p.1 * b j p.2) ∧ c = ∑ j, ‖coef j‖}

/-- **Eq. (atomic)** (p. 2), the atomic representation of the nuclear norm:
"`‖M_ψ‖_{S₁} = min_{ψ = ∑_j c_j a_j ⊗ b_j} ∑_j |c_j|`, where `a_j, b_j` are unit vectors." -/
def AtomicNorm : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → ∀ ψ : Fin m × Fin n → ℂ,
    IsLeast (atomicCosts ψ) (traceNorm (coeffMatrix ψ))

/-- The normalized product vectors, Eq. (atoms) (p. 2):
"`A_{X:Y} := {a ⊗ b : ‖a‖₂ = ‖b‖₂ = 1}`". -/
def productVectors (X Y : Type*) [Fintype X] [Fintype Y] : Set (X × Y → ℂ) :=
  {ψ | ∃ (a : X → ℂ) (b : Y → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
    ψ = fun p => a p.1 * b p.2}

/-- **The unit ball of the atomic norm** (p. 2, after Eq. (atomic)): "Its unit ball is precisely
the convex hull of `A_{X:Y}`, which corresponds to the nuclear-norm unit ball under the
coefficient-matrix identification." Here `‖ψ‖₁ = ‖M_ψ‖_{S₁}` (Eq. (atomic), `AtomicNorm`). The
second part is the form used in the proof of Lemma 1: "the nuclear-norm unit ball is precisely the
convex hull of the coefficient matrices of `A_{X:Y}`". Convex hulls are taken over the reals. -/
def UnitBall : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    {ψ : Fin m × Fin n → ℂ | traceNorm (coeffMatrix ψ) ≤ 1} =
        convexHull ℝ (productVectors (Fin m) (Fin n)) ∧
      {M : Matrix (Fin m) (Fin n) ℂ | traceNorm M ≤ 1} =
        convexHull ℝ (coeffMatrix '' productVectors (Fin m) (Fin n))

/-- **Eq. (pureLN)** (p. 2): for a normalized pure state, "`E_LN(|ψ⟩⟨ψ|) = 2 log ‖M_ψ‖_{S₁}`". -/
def PureLN : Prop :=
  ∀ (m n : ℕ) (ψ : Fin m × Fin n → ℂ), ∑ i, ‖ψ i‖ ^ 2 = 1 →
    logNegativity (vecMulVec ψ (star ψ)) = 2 * Real.logb 2 (traceNorm (coeffMatrix ψ))

/-- **Eq. (kappa) and Appendix B** (p. 2 and p. 5), for arbitrary linear `U`: every `‖L_K‖₁` is a
maximum, and "although it involves a supremum over all finite local ancillas, `κ₁(U)` is a
finite-dimensional maximum ... The maximum in Eq. (kappa) is thus attained with `d_{A'} = d_A` and
`d_{B'} = d_B`." -/
def KappaMaximum : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
    (∀ a' b' : ℕ, 0 < a' → 0 < b' →
      IsGreatest (nuclearRatios (withAncillas U (Fin a') (Fin b')))
        (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) ∧
    IsGreatest (Set.range fun d : ℕ × ℕ => inducedNuclearNorm (withAncillas U (Fin d.1) (Fin d.2)))
      (kappa1 U) ∧
    kappa1 U = inducedNuclearNorm (withAncillas U (Fin dA) (Fin dB))

/-- **Bounds on `κ₁`** (p. 2): "For unitary `U`, in particular, `1 ≤ κ₁(U) ≤ min(d_A, d_B)`." -/
def KappaBounds : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    1 ≤ kappa1 U ∧ kappa1 U ≤ ((min dA dB : ℕ) : ℝ)

/-! ### The value of the capacities (Eq. (sep) and Theorem 2) -/

/-- **Theorem 2, Eq. (main)** (p. 3), with Eq. (sep) (p. 2): "For every finite-dimensional
bipartite unitary `U`, `E(U) = E_Sep(U) = 2 log κ₁(U)`." Here `E(U)` is `assistedCapacity U` and
`E_Sep(U)` is `capacity U` (Eqs. (Call) and (Csep), defined above). The first two
clauses say that both suprema are maxima: the sets are nonempty and bounded above, and the
supremum is attained ("Both capacities ... admit pure product optimizers"), so neither equality
rests on Lean's convention for `sSup` of an empty or unbounded set. (Nonemptiness and boundedness
are also part of the registered `ResourceIndependence`.) -/
def CapacityValue : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    IsGreatest (separableValues U) (capacity U) ∧
    IsGreatest (assistedGains U) (assistedCapacity U) ∧
    assistedCapacity U = capacity U ∧ capacity U = 2 * Real.logb 2 (kappa1 U)

/-! ### Partially transposed two-sided multiplication and the diamond norm -/

/-- The partial transpose on the second factor, `Γ`, as a linear map. -/
def partialTransposeL (X Y : Type*) : Matrix (X × Y) (X × Y) ℂ →ₗ[ℂ] Matrix (X × Y) (X × Y) ℂ where
  toFun := partialTranspose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Two-sided multiplication `Z ↦ U Z V†`. -/
def twoSidedL {n : Type*} [Fintype n] (U V : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Z := U * Z * Vᴴ
  map_add' Z Z' := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Z := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- `Ad_U(Z) := U Z U†`. -/
def adL {n : Type*} [Fintype n] (U : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  twoSidedL U U

/-- Eq. (Q): "`Q_{U,V}(Z) := Γ_B(U Γ_B(Z) V†)`, where `Γ_B` transposes only `B`", for arbitrary
linear operators `U`, `V` on `AB`. -/
def qMap {A B : Type*} [Fintype A] [Fintype B] (U V : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ :=
  partialTransposeL A B ∘ₗ twoSidedL U V ∘ₗ partialTransposeL A B

/-- The map `Γ_B ∘ Ad_U ∘ Γ_B` of Theorem 2. -/
def gammaAdGamma {A B : Type*} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ :=
  partialTransposeL A B ∘ₗ adL U ∘ₗ partialTransposeL A B

/-- `Φ ⊗ id_R` for a linear map `Φ` on `N × N` matrices and a reference system `R`: it maps
`Z = ∑_{ij} Z_{ij} ⊗ |i⟩⟨j|` (with blocks `Z_{ij}` on `N`) to `∑_{ij} Φ(Z_{ij}) ⊗ |i⟩⟨j|`. -/
def tensorId {N : Type*} (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (R : Type*)
    (Z : Matrix (N × R) (N × R) ℂ) : Matrix (N × R) (N × R) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun h h' => Z (h, p.2) (h', q.2)) p.1 q.1

/-- The quotients `‖Ψ(Z)‖_{S₁} / ‖Z‖_{S₁}` over all nonzero `Z`. -/
def traceRatios {N : Type*} [Fintype N] [DecidableEq N] (Ψ : Matrix N N ℂ → Matrix N N ℂ) :
    Set ℝ :=
  {r | ∃ Z : Matrix N N ℂ, Z ≠ 0 ∧ r = traceNorm (Ψ Z) / traceNorm Z}

/-- The induced trace norm `‖Ψ‖_{S₁→S₁} = sup_{Z ≠ 0} ‖Ψ(Z)‖_{S₁} / ‖Z‖_{S₁}`. -/
def inducedTraceNorm {N : Type*} [Fintype N] [DecidableEq N] (Ψ : Matrix N N ℂ → Matrix N N ℂ) :
    ℝ :=
  sSup (traceRatios Ψ)

/-- The diamond norm, Eq. (stmap) (p. 3, after Watrous, Definition 3.43):
"`‖Φ‖_◇ := sup_{m ≥ 1} ‖Φ ⊗ id_m‖_{S₁→S₁}`, where `id_m` acts on `m × m` matrices." -/
def diamondNorm {N : Type*} [Fintype N] [DecidableEq N] (Φ : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) :
    ℝ :=
  ⨆ m : ℕ, inducedTraceNorm (tensorId Φ (Fin (m + 1)))

/-- `Q_{K,L}(Z) := Γ_Y(K Γ_Y(Z) L†)` for `K = U ⊗ I_{A'B'}`, `L = V ⊗ I_{A'B'}` and `Y = BB'`. -/
def qAnc {A B : Type*} [Fintype A] [Fintype B] (U V : Matrix (A × B) (A × B) ℂ) (A' B' : Type*)
    [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  partialTranspose (withAncillas U A' B' * partialTranspose Z * (withAncillas V A' B')ᴴ)

/-- The regrouping `(A × B) × (A' × B') ≃ (A × A') × (B × B')`: a reference system `A'B'` split
into two local ancillas. -/
def regroup (A B A' B' : Type*) : (A × B) × (A' × B') ≃ (A × A') × (B × B') :=
  (Equiv.prodProdProdComm A A' B B').symm

/-- **Eq. (Qextension)** (p. 3): "`Q_{K,L} = Q_{U,V} ⊗ id_{A'B'}`", with the tensor factors
regrouped. -/
def QExtension : Prop :=
  ∀ (dA dB a' b' : ℕ) (U V : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (Z : Matrix ((Fin dA × Fin a') × (Fin dB × Fin b')) ((Fin dA × Fin a') × (Fin dB × Fin b')) ℂ),
    tensorId (qMap U V) (Fin a' × Fin b')
        (Z.submatrix (regroup _ _ _ _) (regroup _ _ _ _)) =
      (qAnc U V (Fin a') (Fin b') Z).submatrix (regroup _ _ _ _) (regroup _ _ _ _)

/-- `Φ ⊗ id_{A'B'}` with the reference system split into two local ancillas: it acts on operators
on `XY = (AA')(BB')`, Alice holding `A'` and Bob holding `B'` (the factors regrouped by
`regroup`). -/
def tensorIdSplit {A B : Type*} (Φ : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (A' B' : Type*) (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  (tensorId Φ (A' × B') (Z.submatrix (regroup A B A' B') (regroup A B A' B'))).submatrix
    (regroup A B A' B').symm (regroup A B A' B').symm

/-- **Splitting the reference** (p. 3, after Eq. (stmap)): "The supremum is unchanged if the
reference is split into two local ancillas, since it can also be assigned entirely to one
party." For every linear map `Φ` on operators on `AB`: the quotients of `Φ ⊗ id_{A'B'}` with the
split reference are those of `Φ ⊗ id_m` with `m = d_{A'} d_{B'}`; the quotients of `Φ ⊗ id_m` are
those with the whole reference assigned to Alice (`d_{A'} = m`, `d_{B'} = 1`); hence `‖Φ‖_◇` is
the supremum of `‖Φ ⊗ id_{A'B'}‖_{S₁→S₁}` over local ancillas of all finite dimensions `≥ 1`. The
two set equalities make the conclusion independent of Lean's conventions for suprema. -/
def SplitReference : Prop :=
  ∀ (dA dB : ℕ) (Φ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →ₗ[ℂ]
      Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
    (∀ a' b' : ℕ, traceRatios (tensorIdSplit Φ (Fin (a' + 1)) (Fin (b' + 1))) =
      traceRatios (tensorId Φ (Fin ((a' + 1) * (b' + 1))))) ∧
    (∀ m : ℕ, traceRatios (tensorId Φ (Fin (m + 1))) =
      traceRatios (tensorIdSplit Φ (Fin (m + 1)) (Fin 1))) ∧
    diamondNorm Φ =
      ⨆ d : ℕ × ℕ, inducedTraceNorm (tensorIdSplit Φ (Fin (d.1 + 1)) (Fin (d.2 + 1)))

/-- **Eq. (rankone)** (p. 3): for any vectors `x`, `y` on `XY`,
"`‖Γ_Y(|x⟩⟨y|)‖_{S₁} = ‖M_x‖_{S₁} ‖M_y‖_{S₁}`". -/
def RankOne : Prop :=
  ∀ (m n : ℕ) (x y : Fin m × Fin n → ℂ),
    traceNorm (partialTranspose (vecMulVec x (star y))) =
      traceNorm (coeffMatrix x) * traceNorm (coeffMatrix y)

/-- **Theorem 1** (p. 3): "For any linear operators `U, V` on a finite-dimensional bipartite
Hilbert space, `‖Q_{U,V}‖_◇ = κ₁(U) κ₁(V)`. The diamond norm is attained on a rank-one product
operator of unit trace norm across `AA':BB'`, with `d_{A'} = d_A` and `d_{B'} = d_B`. In
particular, when `U = V`, one has `‖Q_{U,U}‖_◇ = κ₁(U)²`, and the maximizer can be chosen to be a
pure product state." The first part also says that the suprema defining the diamond norm are
over sets bounded above. A rank-one product operator is `|u⟩⟨v| ⊗ |w⟩⟨z|`; the reference system
is `A'B'`, regrouped by `regroup`. -/
def Factorization : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U V : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
    (BddAbove (Set.range fun m : ℕ => inducedTraceNorm (tensorId (qMap U V) (Fin (m + 1)))) ∧
      ∀ m : ℕ, BddAbove (traceRatios (tensorId (qMap U V) (Fin (m + 1))))) ∧
    diamondNorm (qMap U V) = kappa1 U * kappa1 V ∧
    (∃ (u v : Fin dA × Fin dA → ℂ) (w z : Fin dB × Fin dB → ℂ),
      traceNorm (vecMulVec u (star v) ⊗ₖ vecMulVec w (star z)) = 1 ∧
      traceNorm (tensorId (qMap U V) (Fin dA × Fin dB)
        ((vecMulVec u (star v) ⊗ₖ vecMulVec w (star z)).submatrix (regroup _ _ _ _)
          (regroup _ _ _ _))) = diamondNorm (qMap U V)) ∧
    (U = V → ∃ (a : Fin dA × Fin dA → ℂ) (b : Fin dB × Fin dB → ℂ),
      ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧ traceNorm (productState a b) = 1 ∧
      traceNorm (tensorId (qMap U V) (Fin dA × Fin dB)
        ((productState a b).submatrix (regroup _ _ _ _) (regroup _ _ _ _))) =
        diamondNorm (qMap U V))

/-- **Theorem 2, Eq. (diamond)** (p. 3), with the identification of the capacity with the channel
logarithmic negativity in the abstract and in the entry: for unitary `U`,
"`‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇ = κ₁(U)²`", so that `E_Sep(U) = log ‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇`. The suprema
defining the diamond norm are over sets bounded above. -/
def DiamondIdentity : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    (BddAbove (Set.range fun m : ℕ => inducedTraceNorm (tensorId (gammaAdGamma U) (Fin (m + 1)))) ∧
      ∀ m : ℕ, BddAbove (traceRatios (tensorId (gammaAdGamma U) (Fin (m + 1))))) ∧
    diamondNorm (gammaAdGamma U) = kappa1 U ^ 2 ∧
    capacity U = Real.logb 2 (diamondNorm (gammaAdGamma U))

/-- **Theorem 2, attainment** (p. 3): "Both capacities and the diamond norm admit pure product
optimizers across `AA':BB'`, with `d_{A'} = d_A` and `d_{B'} = d_B`." In the proof, the optimal
pure product input `σ⋆ = |a ⊗ b⟩⟨a ⊗ b|` also attains `κ₁(U)`, and `Z = Γ_Y(σ⋆)`, the pure
product state `|a⟩⟨a| ⊗ |b̄⟩⟨b̄|` of unit trace norm, attains the diamond norm (reference
`A'B'`, regrouped by `regroup`). -/
def Attainment : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    ∃ (a : Fin dA × Fin dA → ℂ) (b : Fin dB × Fin dB → ℂ),
      ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      traceNorm (coeffMatrix (withAncillas U (Fin dA) (Fin dB) *ᵥ fun p => a p.1 * b p.2)) =
        kappa1 U ∧
      logNegativity (withAncillas U (Fin dA) (Fin dB) * productState a b *
        (withAncillas U (Fin dA) (Fin dB))ᴴ) = capacity U ∧
      logNegativity (withAncillas U (Fin dA) (Fin dB) * productState a b *
        (withAncillas U (Fin dA) (Fin dB))ᴴ) - logNegativity (productState a b) =
        assistedCapacity U ∧
      partialTranspose (productState a b) = productState a (star b) ∧
      traceNorm (partialTranspose (productState a b)) = 1 ∧
      traceNorm (tensorId (gammaAdGamma U) (Fin dA × Fin dB)
        ((partialTranspose (productState a b)).submatrix (regroup _ _ _ _) (regroup _ _ _ _))) =
        diamondNorm (gammaAdGamma U)

/-- The values `‖Γ_Y(K Γ_Y(ρ) K†)‖_{S₁} = ‖Q_{K,K}(ρ)‖_{S₁}` over density operators `ρ` on `XY`,
with local ancillas of all finite dimensions: density operators as inputs to the partially
transposed map `Γ_Y ∘ Ad_K ∘ Γ_Y`, equivalently partially transposed density operators `Γ_Y(ρ)`
as inputs to the gate. -/
def campbellDualValues {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ (a' b' : ℕ) (ρ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ),
    IsDensity ρ ∧ r = traceNorm (qAnc U U (Fin a') (Fin b') ρ)}

/-- Campbell's stabilized dual bound, `log₂ sup_{A',B',ρ} ‖Γ_Y(K Γ_Y(ρ) K†)‖_{S₁}`. -/
def campbellDualBound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) : ℝ :=
  Real.logb 2 (sSup (campbellDualValues U))

/-- **Campbell's stabilized dual bound is tight** (Discussion): "the product projector
`Z = Γ_Y(σ⋆)` that attains the diamond norm is positive, and its partial transpose `Γ_Y(Z) = σ⋆`
is also a physical product input. Hence Campbell's stabilized dual bound is tight."
The paper names the bound without defining it; `campbellDualBound` is the bound of Campbell's
Theorem 1 (E. T. Campbell, arXiv:1007.1445v2, Eq. (14)) for the logarithmic negativity. Its dual
problem maximizes `E_LN(K σ K†) = log₂ ‖(K σ K†)^Γ‖_{S₁}` (his Eqs. (4), (5), (10)) over the
operators `σ` whose partial transpose is a density operator (his set `𝒩 = 𝒟^Γ`), with local
ancillas freely available (his Sec. I); writing `σ = Γ_Y(ρ)` gives `campbellDualValues`. A
sentence commented out of the paper's source (`Capacity.tex`, before Theorem 2) describes the
bound in the same way.
For unitary `U`: the supremum in the bound is a maximum, equal to `κ₁(U)²` and to
`‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇`; both capacities equal the bound; and the maximum is attained at
`Z = Γ_Y(σ⋆)`, a density operator whose partial transpose is the pure product input
`σ⋆ = |a ⊗ b⟩⟨a ⊗ b|`, with `d_{A'} = d_A` and `d_{B'} = d_B`. -/
def CampbellTight : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    IsGreatest (campbellDualValues U) (kappa1 U ^ 2) ∧
    campbellDualBound U = Real.logb 2 (diamondNorm (gammaAdGamma U)) ∧
    assistedCapacity U = campbellDualBound U ∧ capacity U = campbellDualBound U ∧
    ∃ (a : Fin dA × Fin dA → ℂ) (b : Fin dB × Fin dB → ℂ),
      ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
      IsDensity (partialTranspose (productState a b)) ∧
      partialTranspose (partialTranspose (productState a b)) = productState a b ∧
      traceNorm (qAnc U U (Fin dA) (Fin dB) (partialTranspose (productState a b))) =
        kappa1 U ^ 2

/-! ### Fixed ancillary dimensions (Discussion) -/

/-- The values `E_LN(K σ K†)` over separable inputs with ancillas of fixed dimensions `a'`, `b'`. -/
def separableValuesAt {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (a' b' : ℕ) : Set ℝ :=
  {r | ∃ σ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ,
    σ ∈ Separable (A × Fin a') (B × Fin b') ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * σ * (withAncillas U (Fin a') (Fin b'))ᴴ)}

/-- The net gains over all density operators with ancillas of fixed dimensions `a'`, `b'`. -/
def assistedGainsAt {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (a' b' : ℕ) : Set ℝ :=
  {r | ∃ ρ : Matrix ((A × Fin a') × (B × Fin b')) ((A × Fin a') × (B × Fin b')) ℂ,
    IsDensity ρ ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * ρ * (withAncillas U (Fin a') (Fin b'))ᴴ)
      - logNegativity ρ}

/-- The net gains over pure inputs `|ψ⟩⟨ψ|` with ancillas of fixed dimensions `a'`, `b'`. -/
def pureGainsAt {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (a' b' : ℕ) : Set ℝ :=
  {r | ∃ ψ : (A × Fin a') × (B × Fin b') → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * vecMulVec ψ (star ψ) *
      (withAncillas U (Fin a') (Fin b'))ᴴ) - logNegativity (vecMulVec ψ (star ψ))}

/-- The values `E_LN(K σ K†)` over pure product inputs with ancillas of fixed dimensions. -/
def pureProductValuesAt {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix (A × B) (A × B) ℂ) (a' b' : ℕ) : Set ℝ :=
  {r | ∃ (a : A × Fin a' → ℂ) (b : B × Fin b' → ℂ), ∑ i, ‖a i‖ ^ 2 = 1 ∧ ∑ j, ‖b j‖ ^ 2 = 1 ∧
    r = logNegativity (withAncillas U (Fin a') (Fin b') * productState a b *
      (withAncillas U (Fin a') (Fin b'))ᴴ)}

/-- **Discussion** (p. 4): "Resource independence holds also at every fixed pair of ancillary
dimensions `d_{A'} ≥ d_A` and `d_{B'} ≥ d_B`": at these dimensions both maxima equal
`2 log κ₁(U)`. -/
def FixedAncillas : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    ∀ a' b' : ℕ, dA ≤ a' → dB ≤ b' →
      IsGreatest (separableValuesAt U a' b') (2 * Real.logb 2 (kappa1 U)) ∧
      IsGreatest (assistedGainsAt U a' b') (2 * Real.logb 2 (kappa1 U))

/-- **Pure-state gains at all fixed ancillary dimensions** (p. 2 and p. 4):
"For unitary `K`, the homogeneity of the quotient in Eq. (induced) implies that `2 log ‖L_K‖₁` is
the maximal pure-state gain of logarithmic negativity for the fixed ancillary dimensions.
Lemma 1 proves that this gain is attained on a product vector across the extended cut." -/
def PureFixedAncillas : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    ∀ a' b' : ℕ, 0 < a' → 0 < b' →
      IsGreatest (pureGainsAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) ∧
      IsGreatest (pureProductValuesAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b'))))

/-- **Pure-state resource independence at all fixed ancillary dimensions** (p. 4): "The argument
does not establish mixed-state resource independence at smaller fixed ancillary dimensions,
although Lemma 1 gives pure-state resource independence for every such choice", with
Eq. (sepbound) (p. 2) at fixed dimensions. For unitary `U` and all `d_{A'}, d_{B'} ≥ 1`, the
separable-input capacity at these dimensions (over all of `Sep(X:Y)`, mixed separable inputs
included) and the largest net gain over pure inputs are both maxima, and both equal
`2 log₂ ‖L_K‖₁` for `K = U ⊗ I_{A'B'}`. -/
def PureResourceIndependence : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    ∀ a' b' : ℕ, 0 < a' → 0 < b' →
      IsGreatest (separableValuesAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b')))) ∧
      IsGreatest (pureGainsAt U a' b')
        (2 * Real.logb 2 (inducedNuclearNorm (withAncillas U (Fin a') (Fin b'))))

/-! ### The semidefinite program (Appendix C) -/

/-- `Ω = ∑_{i,j} |i⟩⟨j| ⊗ |i⟩⟨j|` on `H ⊗ R`, with `R` a copy of `H`. -/
def omegaOp (H : Type*) [DecidableEq H] : Matrix (H × H) (H × H) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- The unnormalized Choi matrix `J(Φ) = (Φ ⊗ id_R)(Ω)`. -/
def choi {H : Type*} [DecidableEq H] (Φ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ) :
    Matrix (H × H) (H × H) ℂ :=
  tensorId Φ H (omegaOp H)

/-- The constraints of Eq. (sdp): "`τ ≥ 0`, `Tr τ = 1`, `W = W†`, `-I_H ⊗ τ ≤ W ≤ I_H ⊗ τ`", with
`τ` on `R` and `W` on `H ⊗ R`, the inequalities in the positive-semidefinite order. -/
def SdpFeasible {H : Type*} [Fintype H] [DecidableEq H] (W : Matrix (H × H) (H × H) ℂ)
    (τ : Matrix H H ℂ) : Prop :=
  τ.PosSemidef ∧ τ.trace = 1 ∧ W.IsHermitian ∧ (W + (1 : Matrix H H ℂ) ⊗ₖ τ).PosSemidef ∧
    ((1 : Matrix H H ℂ) ⊗ₖ τ - W).PosSemidef

/-- The values of the objective `Tr[J(Φ) W]` of Eq. (sdp) at feasible points (real parts; they are
real, as `SDPCharacterization` proves). -/
def sdpValues {H : Type*} [Fintype H] [DecidableEq H] (Φ : Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ) :
    Set ℝ :=
  {r | ∃ (W : Matrix (H × H) (H × H) ℂ) (τ : Matrix H H ℂ), SdpFeasible W τ ∧
    r = (choi Φ * W).trace.re}

/-- **Appendix C, Eq. (sdp)** (p. 5): for `Φ = Γ_B ∘ Ad_U ∘ Γ_B`, "the standard diamond-norm
semidefinite program ... has value `κ₁(U)²` in the unitary case:
`max_{W,τ} Tr[J(Φ) W]` ... The common capacity is the base-two logarithm of this optimum." The
objective is real on feasible points, and the maximum is attained. -/
def SDPCharacterization : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    (∀ W τ, SdpFeasible W τ → (choi (gammaAdGamma U) * W).trace.im = 0) ∧
    IsGreatest (sdpValues (gammaAdGamma U)) (kappa1 U ^ 2) ∧
    capacity U = Real.logb 2 (sSup (sdpValues (gammaAdGamma U))) ∧
    assistedCapacity U = Real.logb 2 (sSup (sdpValues (gammaAdGamma U)))

/-! ### Corollaries (Discussion) -/

/-- The operator Schmidt rank: "the minimum number of product operators in an expansion
`U = ∑_{j=1}^{r(U)} A_j ⊗ B_j`". -/
def opSchmidtRank {A B : Type*} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ) : ℕ :=
  sInf {r | ∃ (P : Fin r → Matrix A A ℂ) (Q : Fin r → Matrix B B ℂ), U = ∑ j, P j ⊗ₖ Q j}

/-- **Eq. (rankbound)** (p. 4): "`0 ≤ E(U) ≤ log r(U) ≤ 2 log min(d_A, d_B)`". -/
def RankBound : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    0 ≤ assistedCapacity U ∧ assistedCapacity U ≤ Real.logb 2 (opSchmidtRank U) ∧
      Real.logb 2 (opSchmidtRank U) ≤ 2 * Real.logb 2 ((min dA dB : ℕ) : ℝ)

/-- The parallel composition `U ⊗ V` of gates on `A₁B₁` and `A₂B₂`, as a gate for the Alice-Bob
partition `A₁A₂ : B₁B₂` "with corresponding local systems grouped together". -/
def tensorGate {A₁ B₁ A₂ B₂ : Type*} (U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (V : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  (U ⊗ₖ V).submatrix (Equiv.prodProdProdComm A₁ A₂ B₁ B₂) (Equiv.prodProdProdComm A₁ A₂ B₁ B₂)

/-- **Multiplicativity of `κ₁`** (p. 4): "the stabilized distortion is multiplicative for
independent bipartite gates", `κ₁(U ⊗ V) = κ₁(U) κ₁(V)`; stated here for arbitrary linear
operators. -/
def KappaMultiplicative : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : ℕ), 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
    ∀ (U : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ)
      (V : Matrix (Fin a₂ × Fin b₂) (Fin a₂ × Fin b₂) ℂ),
      kappa1 (tensorGate U V) = kappa1 U * kappa1 V

/-- **Eq. (add)** (p. 4): "`E(U ⊗ V) = E(U) + E(V)`. The same equality holds for `E_Sep`." The
first two clauses say that both capacities of `U ⊗ V` are maxima (nonempty sets, bounded above,
supremum attained), so the equalities do not rest on Lean's convention for `sSup`; for `U` and `V`
themselves this is part of `CapacityValue` and of the registered `ResourceIndependence`. -/
def Additivity : Prop :=
  ∀ (a₁ b₁ a₂ b₂ : ℕ), 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
    ∀ U ∈ unitaryGroup (Fin a₁ × Fin b₁) ℂ, ∀ V ∈ unitaryGroup (Fin a₂ × Fin b₂) ℂ,
      IsGreatest (assistedGains (tensorGate U V)) (assistedCapacity (tensorGate U V)) ∧
      IsGreatest (separableValues (tensorGate U V)) (capacity (tensorGate U V)) ∧
      assistedCapacity (tensorGate U V) = assistedCapacity U + assistedCapacity V ∧
      capacity (tensorGate U V) = capacity U + capacity V

/-- **Submultiplicativity of `κ₁`** (p. 4), for arbitrary composable linear operators:
`κ₁(UV) ≤ κ₁(U) κ₁(V)`. -/
def KappaSubmultiplicative : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U V : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
    kappa1 (U * V) ≤ kappa1 U * kappa1 V

/-- **Subadditivity** (p. 4): "Submultiplicativity of the stabilized distortion also gives
`E(UV) ≤ E(U) + E(V)` for composable gates" (and so for `E_Sep`). -/
def Subadditivity : Prop :=
  ∀ (dA dB : ℕ), 0 < dA → 0 < dB → ∀ U ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
    ∀ V ∈ unitaryGroup (Fin dA × Fin dB) ℂ,
      assistedCapacity (U * V) ≤ assistedCapacity U + assistedCapacity V ∧
      capacity (U * V) ≤ capacity U + capacity V

/-! ### Bridges between the formal definitions and the physics -/

/-- The partial transpose on the first factor: `⟨x, y| ρ^{Γ_A} |x', y'⟩ = ⟨x', y| ρ |x, y'⟩`. -/
def partialTransposeA {X Y : Type*} (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  Matrix.of fun p q => ρ (q.1, p.2) (p.1, q.2)

/-- **Local unitary invariance** (p. 1): "Logarithmic negativity is invariant under local
unitaries": `‖Γ((u ⊗ w) ρ (u ⊗ w)†)‖₁ = ‖Γ(ρ)‖₁` for all unitaries `u`, `w`. -/
def LocalUnitaryInvariance : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ), ∀ u ∈ unitaryGroup X ℂ, ∀ w ∈ unitaryGroup Y ℂ,
      traceNorm (partialTranspose ((u ⊗ₖ w) * ρ * (u ⊗ₖ w)ᴴ)) = traceNorm (partialTranspose ρ)

/-- **Local isometries** (Appendix A): "local isometries, which preserve the nonzero Schmidt
coefficients, preserve the pure-state logarithmic negativity". For isometries `V : X → X'` and
`W : Y → Y'` (`V† V = 1`, `W† W = 1`) and every vector `ψ` on `X ⊗ Y` (normalized or not), the
nuclear norm of the coefficient matrix (the sum of the Schmidt coefficients, as used in
Appendix B) and `E_LN(|ψ⟩⟨ψ|)` are unchanged by `V ⊗ W`. -/
def LocalIsometryInvariance : Prop :=
  ∀ (X Y X' Y' : Type) [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq X]
    [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] (V : Matrix X' X ℂ) (W : Matrix Y' Y ℂ),
    Vᴴ * V = 1 → Wᴴ * W = 1 → ∀ ψ : X × Y → ℂ,
      traceNorm (coeffMatrix ((V ⊗ₖ W) *ᵥ ψ)) = traceNorm (coeffMatrix ψ) ∧
      logNegativity (vecMulVec ((V ⊗ₖ W) *ᵥ ψ) (star ((V ⊗ₖ W) *ᵥ ψ))) =
        logNegativity (vecMulVec ψ (star ψ))

/-- **Independence of the local bases** (Appendix A: "The result is independent of the local
basis used for partial transposition"): the matrix of `ρ` in the orthonormal product basis
formed by the columns of unitaries `u` and `w` is `(u ⊗ w)† ρ (u ⊗ w)`, and the trace norm of
its partial transpose is that of `ρ^Γ`. -/
def BasisIndependence : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ), ∀ u ∈ unitaryGroup X ℂ, ∀ w ∈ unitaryGroup Y ℂ,
      traceNorm (partialTranspose ((u ⊗ₖ w)ᴴ * ρ * (u ⊗ₖ w))) = traceNorm (partialTranspose ρ)

/-- **The transpose convention**: transposing the first party instead of the second gives the
same trace norm, `‖ρ^{Γ_A}‖₁ = ‖ρ^{Γ_B}‖₁`. -/
def TransposeConvention : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (X × Y) (X × Y) ℂ),
      traceNorm (partialTransposeA ρ) = traceNorm (partialTranspose ρ)

open scoped MatrixOrder in
/-- **The trace norm is `Tr √(M† M)`** (p. 1: "`‖Z‖_{S₁} = Tr √(Z† Z)`"), with Mathlib's square root
`CFC.sqrt` of the positive semidefinite matrix `M† M` (continuous functional calculus, matrix
order `MatrixOrder`). -/
def TraceNormCFC : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ),
    traceNorm M = (CFC.sqrt (Mᴴ * M)).trace.re


/-- **OQM E36, resource independence.** For every bipartite unitary of every finite dimension, prior
entanglement does not raise the entangling capacity measured by the logarithmic negativity. The
`sorry` marks the statement to be proved; the proof is `E36.resourceIndependence` in
`E36/Main.lean`, which `Solution.lean` imports. -/
theorem resourceIndependence : ResourceIndependence := by
  sorry

/-! ### The theorems of version 2

Each `sorry` below marks a statement to be proved; it is not a proof. `E36/MainMore.lean` proves
each theorem, with the same name and statement, from the definitions of `E36/Defs.lean`. -/

/-- **Lemma 1.** The induced nuclear norm `‖L_K‖₁` is a maximum, attained on a normalized
product vector. -/
theorem lemma1 : Lemma1 := by
  sorry

/-- **Eq. (atomic).** `‖M_ψ‖₁` is the least cost `∑ |c_j|` of a decomposition of `ψ` into
normalized product vectors. -/
theorem atomicNorm : AtomicNorm := by
  sorry

/-- **The unit ball of the atomic norm** is the convex hull of the normalized product vectors. -/
theorem unitBall : UnitBall := by
  sorry

/-- **Eq. (pureLN).** `E_LN(|ψ⟩⟨ψ|) = 2 log₂ ‖M_ψ‖₁` for every normalized vector `ψ`. -/
theorem pureLN : PureLN := by
  sorry

/-- **Eq. (kappa) and Appendix B.** `κ₁(U)` is a maximum, attained with `d_{A'} = d_A` and
`d_{B'} = d_B`. -/
theorem kappaMaximum : KappaMaximum := by
  sorry

/-- **Bounds on `κ₁`.** `1 ≤ κ₁(U) ≤ min(d_A, d_B)` for every unitary `U`. -/
theorem kappaBounds : KappaBounds := by
  sorry

/-- **Theorem 2, Eq. (main).** `E(U) = E_Sep(U) = 2 log₂ κ₁(U)`, both suprema attained. -/
theorem capacityValue : CapacityValue := by
  sorry

/-- **Eq. (Qextension).** `Q_{K,L} = Q_{U,V} ⊗ id_{A'B'}`. -/
theorem qExtension : QExtension := by
  sorry

/-- **Splitting the reference.** The diamond norm is unchanged when the reference system is
split into two local ancillas. -/
theorem splitReference : SplitReference := by
  sorry

/-- **Eq. (rankone).** `‖Γ_Y(|x⟩⟨y|)‖₁ = ‖M_x‖₁ ‖M_y‖₁`. -/
theorem rankOne : RankOne := by
  sorry

/-- **Theorem 1.** `‖Q_{U,V}‖_◇ = κ₁(U) κ₁(V)`, attained on a rank-one product operator. -/
theorem factorization : Factorization := by
  sorry

/-- **Theorem 2, Eq. (diamond).** `‖Γ_B ∘ Ad_U ∘ Γ_B‖_◇ = κ₁(U)²`, and `E_Sep(U)` is its
logarithm. -/
theorem diamondIdentity : DiamondIdentity := by
  sorry

/-- **Theorem 2, attainment.** A pure product input with `d_{A'} = d_A` and `d_{B'} = d_B`
attains both capacities, `κ₁(U)` and the diamond norm. -/
theorem attainment : Attainment := by
  sorry

/-- **Campbell's stabilized dual bound is tight** for every unitary. -/
theorem campbellTight : CampbellTight := by
  sorry

/-- **Fixed ancillary dimensions.** For `d_{A'} ≥ d_A` and `d_{B'} ≥ d_B`, both maxima equal
`2 log₂ κ₁(U)`. -/
theorem fixedAncillas : FixedAncillas := by
  sorry

/-- **Pure-state gains at all fixed ancillary dimensions** are at most `2 log₂ ‖L_K‖₁`, with
equality on a product vector. -/
theorem pureFixedAncillas : PureFixedAncillas := by
  sorry

/-- **Pure-state resource independence at all fixed ancillary dimensions.** -/
theorem pureResourceIndependence : PureResourceIndependence := by
  sorry

/-- **Appendix C, Eq. (sdp).** The semidefinite program has value `κ₁(U)²`, and both
capacities are its logarithm. -/
theorem sdpCharacterization : SDPCharacterization := by
  sorry

/-- **Eq. (rankbound).** `0 ≤ E(U) ≤ log₂ r(U) ≤ 2 log₂ min(d_A, d_B)`. -/
theorem rankBound : RankBound := by
  sorry

/-- **Multiplicativity of `κ₁`.** `κ₁(U ⊗ V) = κ₁(U) κ₁(V)`. -/
theorem kappaMultiplicative : KappaMultiplicative := by
  sorry

/-- **Eq. (add).** `E(U ⊗ V) = E(U) + E(V)`, and the same for `E_Sep`. -/
theorem additivity : Additivity := by
  sorry

/-- **Submultiplicativity of `κ₁`.** `κ₁(UV) ≤ κ₁(U) κ₁(V)`. -/
theorem kappaSubmultiplicative : KappaSubmultiplicative := by
  sorry

/-- **Subadditivity.** `E(UV) ≤ E(U) + E(V)`, and the same for `E_Sep`. -/
theorem subadditivity : Subadditivity := by
  sorry

/-- **Local unitary invariance** of `‖ρ^Γ‖₁`. -/
theorem localUnitaryInvariance : LocalUnitaryInvariance := by
  sorry

/-- **Local isometries** preserve `‖M_ψ‖₁` and the logarithmic negativity of `|ψ⟩⟨ψ|`. -/
theorem localIsometryInvariance : LocalIsometryInvariance := by
  sorry

/-- **Independence of the local bases** used for the partial transpose. -/
theorem basisIndependence : BasisIndependence := by
  sorry

/-- **The transpose convention.** `‖ρ^{Γ_A}‖₁ = ‖ρ^{Γ_B}‖₁`. -/
theorem transposeConvention : TransposeConvention := by
  sorry

/-- **The trace norm is `Re Tr √(M† M)`**, with Mathlib's `CFC.sqrt`. -/
theorem traceNormCFC : TraceNormCFC := by
  sorry

end E36
