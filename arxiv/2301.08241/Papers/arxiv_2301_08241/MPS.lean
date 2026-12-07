module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.GenericWielandt
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Matrix Product States, Injectivity, and Parent Hamiltonians

This module formalizes Section 5.1 ("Matrix Product States (MPS)") of Yifan Jia and Ángela Capel,
*A generic quantum Wielandt's inequality* (`arXiv:2301.08241v3`), proved under standard Lean axioms:

- `mpsState`, `mpsGamma`, `mpsState_eq_mpsGamma_one`: translation-invariant Matrix Product States
  with periodic boundary conditions and the virtual-to-physical contraction map
  `Γ_L : M_n(ℂ) →ₗ[ℂ] ((Fin L → Fin g) → ℂ)`.
- `injective_mpsGamma_iff_wordSpan_eq_top`, `injective_mpsGamma_iff_wieLength_le`: the Perez-García
  et al. (2006) equivalence between injectivity of `Γ_L`, full `ℂ`-linear span of length-`L`
  matrix products, and the Wie-length bound `Wieℓ(A) ≤ L`.
- `generic_mpsGamma_injective`: Corollary 1 (`cor:generic_L_MPS`), showing that for `2 ≤ g`,
  `1 ≤ n`, and `2 * Nat.clog g n ≤ L`, `Γ_L` is injective almost surely with respect to Lebesgue
  measure on `(Fin g → Matrix (Fin n) (Fin n) ℂ)`.
- `mpsLocalInteractionProj`, `mpsParentHamiltonian`, `mps_unique_ground_state_of_injective`,
  `generic_mps_unique_ground_state`: the `(L + 1)`-local frustration-free parent Hamiltonian on a
  periodic ring of `M ≥ L + 1` sites, proving that it is Hermitian and positive semidefinite,
  annihilates `mpsStateVec A`, has 1-dimensional ground-state kernel `ℂ ∙ mpsStateVec A` whenever
  `Γ_L` is injective (`1 ≤ n`, `1 ≤ L`, `L + 1 ≤ M`), and almost surely admits `mpsStateVec A` as
  its unique ground state at `L = 2 * Nat.clog g n` (Corollary 2, `cor:generic_L_MPS_Interpret`).
- `IsConditionC1`, `InjectivityGammaLConjecture`: Condition C1 and Conjecture 4
  (`conj:injectivityGammaL`) on the quadratic scaling `L(n) = Θ(n ^ 2)` of the injectivity index.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

section MPSDefinitions

variable {g n L : ℕ}

/-- The translation-invariant Matrix Product State (MPS) with periodic boundary conditions on `L`
sites of physical dimension `g` and bond dimension `n`, defined in computational-basis coordinates
by `w ↦ tr(A (w 0) * ... * A (w (L - 1)))`. -/
def mpsState (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : (Fin L → Fin g) → ℂ :=
  fun w ↦ (wordProd A w).trace

theorem mpsState_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    mpsState (L := L) A = fun w ↦ (wordProd A w).trace := rfl

@[simp, grind =]
theorem mpsState_apply (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (w : Fin L → Fin g) :
    mpsState A w = (wordProd A w).trace := rfl

/-- The virtual-to-physical MPS contraction map
`Γ_L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin L → Fin g) → ℂ)`, sending
`X ↦ (w ↦ tr(X * A (w 0) * ... * A (w (L - 1))))`. -/
def mpsGamma (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin L → Fin g) → ℂ) where
  toFun X w := (X * wordProd A w).trace
  map_add' X Y := by
    ext w
    simp [add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext w
    simp [Matrix.trace_smul]

theorem mpsGamma_def (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    ⇑(mpsGamma (L := L) A) = fun X w ↦ (X * wordProd A w).trace := rfl

@[simp, grind =]
theorem mpsGamma_apply (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin L → Fin g) :
    mpsGamma A X w = (X * wordProd A w).trace := rfl

/-- Evaluating `Γ_L` at the identity matrix `1 : Matrix (Fin n) (Fin n) ℂ` recovers `mpsState A`. -/
theorem mpsState_eq_mpsGamma_one (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    mpsState (L := L) A = mpsGamma A 1 := by
  ext w
  simp

end MPSDefinitions

section InjectivityEquivalence

variable {g n L : ℕ}

private def traceLeftLin (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ X

private lemma traceLeftLin_apply (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceLeftLin n X Y = (X * Y).trace := rfl

private lemma traceLeftLin_eq_zero_iff (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    traceLeftLin n X = 0 ↔ X = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by ext Y; simp [traceLeftLin_apply, h]⟩
  ext i j
  have hij : (X * Matrix.single j i (1 : ℂ)).trace = 0 := by
    simpa [traceLeftLin_apply] using LinearMap.congr_fun h (Matrix.single j i (1 : ℂ))
  have htr : (X * Matrix.single j i (1 : ℂ)).trace = X i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (by simp),
      Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj]) (by simp)]
    simp
  rwa [htr] at hij

private def tracePairingToDual (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun := traceLeftLin n
  map_add' X Y := by
    ext Z
    simp [traceLeftLin_apply, add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext Z
    simp [traceLeftLin_apply, Matrix.trace_smul]

private lemma tracePairingToDual_surjective (n : ℕ) :
    Function.Surjective (tracePairingToDual n) := by
  have hinj : Function.Injective (tracePairingToDual n) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro X hX
    rw [LinearMap.mem_ker] at hX
    exact (traceLeftLin_eq_zero_iff n X).mp hX
  have hfin : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) =
      Module.finrank ℂ (Module.Dual ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
    (Subspace.dual_finrank_eq).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

/-- **Injectivity Equivalence** (Perez-García et al. 2006): `Γ_L` is injective if and only if the
length-`L` matrix products span `Matrix (Fin n) (Fin n) ℂ`. -/
theorem injective_mpsGamma_iff_wordSpan_eq_top (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    Function.Injective (mpsGamma (L := L) A) ↔ wordSpan A L = ⊤ := by
  constructor
  · intro hinj
    by_contra hne
    have hlt : wordSpan A L < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top (wordSpan A L) hlt
    obtain ⟨X, rfl⟩ := tracePairingToDual_surjective n φ
    have hX_ne : X ≠ 0 := fun h0 ↦
      hφ_ne (by ext Y; simp [tracePairingToDual, traceLeftLin_apply, h0])
    have hgamma_zero : mpsGamma (L := L) A X = 0 := by
      ext w
      have hmem : wordProd A w ∈ LinearMap.ker (tracePairingToDual n X) :=
        hφ_ker (wordProd_mem_wordSpan A w)
      simpa [tracePairingToDual, traceLeftLin_apply] using hmem
    exact hX_ne (hinj (hgamma_zero.trans (map_zero (mpsGamma (L := L) A)).symm))
  · intro htop
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro X hX
    rw [LinearMap.mem_ker] at hX
    have hle : wordSpan A L ≤ LinearMap.ker (traceLeftLin n X) := by
      rw [wordSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      simpa [traceLeftLin_apply] using congr_fun hX w
    rw [htop, top_le_iff] at hle
    exact (traceLeftLin_eq_zero_iff n X).mp (LinearMap.ker_eq_top.mp hle)

/-- **Wie-Length Characterization of MPS Injectivity**: assuming either `1 ≤ wieLength A` or
`2 ≤ n` (so that full word-span stabilizes for lengths `≥ wieLength A`), `Γ_L` is injective if and
only if `A` is a Wie-generating system with `wieLength A ≤ L`. -/
theorem injective_mpsGamma_iff_wieLength_le (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hpos : 1 ≤ wieLength A ∨ 2 ≤ n) :
    Function.Injective (mpsGamma (L := L) A) ↔ IsWieGeneratingSystem A ∧ wieLength A ≤ L := by
  rw [injective_mpsGamma_iff_wordSpan_eq_top]
  exact ⟨fun htop ↦ ⟨⟨L, htop⟩, wieLength_le_of_wordSpan_eq_top htop⟩,
    fun ⟨hwie, hle⟩ ↦ wieLength_stabilizes hwie hpos hle⟩

/-- For bond dimension `2 ≤ n`, `Γ_L` is injective if and only if `A` is a Wie-generating system
with `wieLength A ≤ L`. -/
theorem injective_mpsGamma_iff_wieLength_le_of_two_le (hn : 2 ≤ n)
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    Function.Injective (mpsGamma (L := L) A) ↔ IsWieGeneratingSystem A ∧ wieLength A ≤ L :=
  injective_mpsGamma_iff_wieLength_le A (Or.inr hn)

/-- Monotonicity of injectivity in the block length: if `1 ≤ k`, `k ≤ L`, and `Γ_k` is injective,
then `Γ_L` is injective. -/
theorem injective_mpsGamma_of_injective_of_le {k L : ℕ} (hk : 1 ≤ k) (hkL : k ≤ L)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hinj : Function.Injective (mpsGamma (L := k) A)) :
    Function.Injective (mpsGamma (L := L) A) := by
  rw [injective_mpsGamma_iff_wordSpan_eq_top] at hinj ⊢
  exact wordSpan_eq_top_of_ge hk hinj hkL

/-- When `1 ≤ n`, `1 ≤ k`, `k ≤ M`, and `Γ_k` is injective, the periodic MPS state on `M` sites
is nonzero. -/
theorem mpsState_ne_zero_of_injective (hn : 1 ≤ n) {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (hinj : Function.Injective (mpsGamma (L := k) A)) :
    mpsState (L := M) A ≠ 0 := by
  have htop : wordSpan A M = ⊤ :=
    wordSpan_eq_top_of_ge hk ((injective_mpsGamma_iff_wordSpan_eq_top A).mp hinj) hkM
  intro hzero
  have htr0 : wordSpan A M ≤ LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
    rw [wordSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    simpa [mpsState_apply] using congr_fun hzero w
  rw [htop, top_le_iff] at htr0
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).trace = 0 := by
    have hmem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈
        LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ) := htr0 ▸ Submodule.mem_top
    simpa using hmem
  rw [Matrix.trace_one, Fintype.card_fin] at h1
  exact Nat.cast_ne_zero.mpr (by omega) h1

end InjectivityEquivalence

section GenericInjectivity

private lemma wordSpan_one_dim_eq_top_of_ne_zero {g L : ℕ}
    {A : Fin g → Matrix (Fin 1) (Fin 1) ℂ} (hA : A ≠ 0) :
    wordSpan A L = ⊤ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin g, A j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (funext hall)
  have hj0_entry : (A j₀) 0 0 ≠ 0 := fun h0 ↦
    hj₀ (by ext a b; fin_cases a; fin_cases b; exact h0)
  let w₀ : Fin L → Fin g := fun _ ↦ j₀
  have hpow : ∀ m : ℕ, (wordProd A (fun _ : Fin m ↦ j₀)) 0 0 = ((A j₀) 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp [wordProd_zero]
    | succ m ih =>
      rw [wordProd_succ, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
      have hm : (wordProd A (fun _ : Fin m ↦ j₀)) 0 0 = ((A j₀) 0 0) ^ m := ih
      simp [hm, pow_succ']
  have hprod_ne : wordProd A w₀ ≠ 0 := by
    intro h0
    have hentry := congr_fun (congr_fun h0 0) 0
    rw [hpow L, Matrix.zero_apply, pow_eq_zero_iff'] at hentry
    exact hj0_entry hentry.1
  have hli : LinearIndependent ℂ (fun _ : Unit ↦ wordProd A w₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    rcases u with ⟨⟩
    have hc0 : c () • wordProd A w₀ = 0 := by simpa using hc
    exact (smul_eq_zero.mp hc0).resolve_right hprod_ne
  have hsp : Submodule.span ℂ (Set.range (fun _ : Unit ↦ wordProd A w₀)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_unit, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one]
  refine top_unique ?_
  rw [← hsp, wordSpan_def]
  exact Submodule.span_mono fun _ ⟨_, hp⟩ ↦ ⟨w₀, hp⟩

private lemma volume_singleton_zero_one_dim {g : ℕ} (hg : 2 ≤ g) :
    MeasureTheory.volume ({0} : Set (Fin g → Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
  refine MeasureTheory.measure_mono_null (fun A hA ↦ ?_)
    (volume_setOf_matrixTuple_poly_eq_zero (MvPolynomial.X_ne_zero (⟨0, by omega⟩, 0, 0)))
  rw [Set.mem_singleton_iff] at hA
  subst hA
  simp

/-- For `2 ≤ g`, `1 ≤ n`, and `2 * Nat.clog g n ≤ L`, the set of `g`-tuples
`A : Fin g → Matrix (Fin n) (Fin n) ℂ` for which `Γ_L` is not injective has Lebesgue measure
zero. -/
theorem generic_mpsGamma_injective {g n L : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hL : 2 * Nat.clog g n ≤ L) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ | ¬ Function.Injective (mpsGamma (L := L) A)} = 0 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hsub : {A : Fin g → Matrix (Fin 1) (Fin 1) ℂ |
        ¬ Function.Injective (mpsGamma (L := L) A)} ⊆ {0} := by
      intro A hA
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hA ⊢
      by_contra hne
      exact hA ((injective_mpsGamma_iff_wordSpan_eq_top A).mpr
        (wordSpan_one_dim_eq_top_of_ne_zero hne))
    exact MeasureTheory.measure_mono_null hsub (volume_singleton_zero_one_dim hg)
  · refine MeasureTheory.measure_mono_null (fun A hA ↦ ?_)
      (volume_setOf_wordSpan_ne_top_two_mul_clog hg hn)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro htop
    exact hA ((injective_mpsGamma_iff_wordSpan_eq_top A).mpr
      (wordSpan_eq_top_of_two_le hn2 htop hL))

/-- Generic injectivity of `Γ_L` stated with `⌈Real.logb g n⌉₊`: for `2 ≤ g`, `1 ≤ n`,
and `2 * ⌈Real.logb g n⌉₊ ≤ L`, `Γ_L` is injective almost surely with respect to Lebesgue
measure. -/
theorem generic_mpsGamma_injective_clog_real {g n L : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hL : 2 * ⌈Real.logb g n⌉₊ ≤ L) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ | ¬ Function.Injective (mpsGamma (L := L) A)} = 0 := by
  rw [← nat_clog_eq_ceil_logb hg hn] at hL
  exact generic_mpsGamma_injective hg hn hL

end GenericInjectivity

section ParentHamiltonian

/-- The MPS state on `M` sites viewed as a vector in `EuclideanSpace ℂ (Fin M → Fin g)`. -/
def mpsStateVec {g n M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin M → Fin g) :=
  WithLp.toLp 2 (mpsState (L := M) A)

@[simp]
theorem mpsStateVec_ofLp {g n M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    (mpsStateVec (M := M) A).ofLp = mpsState (L := M) A := rfl

theorem mpsStateVec_ne_zero_iff {g n M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    mpsStateVec (M := M) A ≠ 0 ↔ mpsState (L := M) A ≠ 0 := by
  constructor
  · intro hne h0
    apply hne
    ext w
    exact congr_fun h0 w
  · intro hne h0
    apply hne
    ext w
    exact congr_fun (congr_arg WithLp.ofLp h0) w

/-- The range of `Γ_K` embedded in `EuclideanSpace ℂ (Fin K → Fin g)`. -/
def mpsRangeSubmodule {g n : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (K : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin K → Fin g)) :=
  (LinearMap.range (mpsGamma (L := K) A)).map
    (WithLp.linearEquiv 2 ℂ ((Fin K → Fin g) → ℂ)).symm.toLinearMap

theorem mem_mpsRangeSubmodule_iff {g n K : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin K → Fin g)) :
    v ∈ mpsRangeSubmodule A K ↔ ∃ X : Matrix (Fin n) (Fin n) ℂ, mpsGamma A X = v.ofLp := by
  simp only [mpsRangeSubmodule, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨X, rfl⟩
  · rintro ⟨X, hX⟩
    exact ⟨v.ofLp, ⟨X, hX⟩, rfl⟩

/-- The `(L + 1)`-site local interaction projection `P = proj_{(range Γ_{L+1})ᗮ}` on
`EuclideanSpace ℂ (Fin (L + 1) → Fin g)`. -/
def mpsLocalInteractionProj {g n : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (L : ℕ) :
    EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g) :=
  have := (mpsRangeSubmodule A (L + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
  have : (mpsRangeSubmodule A (L + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  (mpsRangeSubmodule A (L + 1))ᗮ.starProjection

/-- Periodic site index `k + m` on a ring of `M` sites (`[NeZero M]`). -/
def ringSite (M : ℕ) [NeZero M] (k : ZMod M) (m : ℕ) : Fin M :=
  ⟨(k + (m : ZMod M)).val, ZMod.val_lt _⟩

@[simp]
theorem ringSite_zero (M : ℕ) [NeZero M] (k : ZMod M) :
    ringSite M k 0 = ⟨k.val, ZMod.val_lt k⟩ := by
  simp [ringSite]

theorem ringSite_succ_left (M : ℕ) [NeZero M] (k : ZMod M) (m : ℕ) :
    ringSite M (k + 1) m = ringSite M k (m + 1) := by
  have hz : (k + 1) + (m : ZMod M) = k + ((m + 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_add_one]
    ring
  exact Fin.ext (congr_arg ZMod.val hz)

theorem ringSite_add_left (M : ℕ) [NeZero M] (k : ZMod M) (r m : ℕ) :
    ringSite M (k + (r : ZMod M)) m = ringSite M k (r + m) := by
  simp [ringSite, Nat.cast_add, add_assoc]

theorem ringSite_add_mod (M : ℕ) [NeZero M] (k : ZMod M) (m : ℕ) :
    ringSite M k (m + M) = ringSite M k m := by
  simp [ringSite, Nat.cast_add]

theorem ringSite_inj_of_lt {M : ℕ} [NeZero M] (k : ZMod M) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < M) (hm₂ : m₂ < M) (heq : ringSite M k m₁ = ringSite M k m₂) :
    m₁ = m₂ := by
  have hval : (k + (m₁ : ZMod M)).val = (k + (m₂ : ZMod M)).val := congr_arg Fin.val heq
  have hz : (k + (m₁ : ZMod M)) = (k + (m₂ : ZMod M)) := ZMod.val_injective M hval
  have hm_eq : (m₁ : ZMod M) = (m₂ : ZMod M) := add_left_cancel hz
  have hv := congr_arg ZMod.val hm_eq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hv
  exact hv

/-- The contiguous `(L + 1)`-site block embedding `t ↦ ringSite M k t.1` on a periodic ring of
`M ≥ L + 1` sites. -/
def mpsSiteBlock (M L : ℕ) (hM : L + 1 ≤ M) (k : ZMod M) : Fin (L + 1) ↪ Fin M where
  toFun t :=
    have : NeZero M := ⟨by omega⟩
    ringSite M k t.1
  inj' t₁ t₂ h := by
    have : NeZero M := ⟨by omega⟩
    exact Fin.ext (ringSite_inj_of_lt k (by omega) (by omega) h)

/-- The complement of the `(L + 1)`-site block starting at `k` in a ring of `M` sites. -/
abbrev MpsRestSite (M L : ℕ) (hM : L + 1 ≤ M) (k : ZMod M) : Type :=
  {s : Fin M // s ∉ Set.range (mpsSiteBlock M L hM k)}

/-- Bijective decomposition of `M`-site configurations into the `(L + 1)`-site block at `k` and
the remaining `M - (L + 1)` sites. -/
def mpsSplitConfig {g M L : ℕ} (hM : L + 1 ≤ M) (k : ZMod M) :
    (Fin M → Fin g) ≃ (Fin (L + 1) → Fin g) × (MpsRestSite M L hM k → Fin g) where
  toFun w := (fun t ↦ w (mpsSiteBlock M L hM k t), fun r ↦ w r.1)
  invFun uv s := by
    classical
    exact if hs : s ∈ Set.range (mpsSiteBlock M L hM k) then
      uv.1 (Classical.choose hs)
    else
      uv.2 ⟨s, hs⟩
  left_inv w := by
    classical
    ext s
    dsimp only
    split_ifs with hs
    · rw [Classical.choose_spec hs]
    · rfl
  right_inv uv := by
    classical
    refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · dsimp only
      split_ifs with hs'
      · exact congr_arg uv.1 ((mpsSiteBlock M L hM k).injective (Classical.choose_spec hs'))
      · exfalso
        exact hs' ⟨x, rfl⟩
    · dsimp only
      split_ifs with hs'
      · exact absurd hs' x.2
      · rfl

/-- Restrict a global state `ψ` to the `(L + 1)`-site block at `k` conditioned on exterior
configuration `v`. -/
def mpsSliceBlock {g M L : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (ψ : EuclideanSpace ℂ (Fin M → Fin g)) (v : MpsRestSite M L hM k → Fin g) :
    EuclideanSpace ℂ (Fin (L + 1) → Fin g) :=
  WithLp.toLp 2 fun u ↦ ψ.ofLp ((mpsSplitConfig hM k).symm (u, v))

private lemma mpsSliceBlock_ofLp {g M L : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (ψ : EuclideanSpace ℂ (Fin M → Fin g)) (v : MpsRestSite M L hM k → Fin g)
    (u : Fin (L + 1) → Fin g) :
    (mpsSliceBlock hM k ψ v).ofLp u = ψ.ofLp ((mpsSplitConfig hM k).symm (u, v)) := rfl

private lemma mpsSliceBlock_add {g M L : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M → Fin g)) (v : MpsRestSite M L hM k → Fin g) :
    mpsSliceBlock hM k (ψ₁ + ψ₂) v = mpsSliceBlock hM k ψ₁ v + mpsSliceBlock hM k ψ₂ v := by
  ext u
  rfl

private lemma mpsSliceBlock_smul {g M L : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (c : ℂ) (ψ : EuclideanSpace ℂ (Fin M → Fin g)) (v : MpsRestSite M L hM k → Fin g) :
    mpsSliceBlock hM k (c • ψ) v = c • mpsSliceBlock hM k ψ v := by
  ext u
  rfl

/-- Embed a local `(L + 1)`-site operator `P` onto sites `k, k + 1, ..., k + L` of a periodic ring
of `M ≥ L + 1` sites, acting as the identity on the remaining `M - (L + 1)` sites. -/
def mpsEmbedLocalOp {g L M : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g)) :
    EuclideanSpace ℂ (Fin M → Fin g) →L[ℂ] EuclideanSpace ℂ (Fin M → Fin g) :=
  let lin : EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ] EuclideanSpace ℂ (Fin M → Fin g) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun w ↦
        (P (mpsSliceBlock hM k ψ ((mpsSplitConfig hM k w).2))).ofLp ((mpsSplitConfig hM k w).1)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext w
        simp [mpsSliceBlock_add, map_add]
      map_smul' := fun c ψ ↦ by
        ext w
        simp [mpsSliceBlock_smul, map_smul] }
  ⟨lin, lin.continuous_of_finiteDimensional⟩

private lemma mpsEmbedLocalOp_ofLp {g L M : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g))
    (ψ : EuclideanSpace ℂ (Fin M → Fin g)) (w : Fin M → Fin g) :
    (mpsEmbedLocalOp hM k P ψ).ofLp w =
      (P (mpsSliceBlock hM k ψ ((mpsSplitConfig hM k w).2))).ofLp
        ((mpsSplitConfig hM k w).1) := rfl

private lemma inner_mpsEmbedLocalOp {g L M : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g))
    (ψ φ : EuclideanSpace ℂ (Fin M → Fin g)) :
    inner ℂ ψ (mpsEmbedLocalOp hM k P φ) =
      ∑ v : MpsRestSite M L hM k → Fin g,
        inner ℂ (mpsSliceBlock hM k ψ v) (P (mpsSliceBlock hM k φ v)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Equiv.sum_comp (mpsSplitConfig hM k).symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mpsSliceBlock_ofLp, mpsEmbedLocalOp_ofLp, Equiv.apply_symm_apply]

private lemma inner_mpsEmbedLocalOp_left {g L M : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    (P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g))
    (ψ φ : EuclideanSpace ℂ (Fin M → Fin g)) :
    inner ℂ (mpsEmbedLocalOp hM k P ψ) φ =
      ∑ v : MpsRestSite M L hM k → Fin g,
        inner ℂ (P (mpsSliceBlock hM k ψ v)) (mpsSliceBlock hM k φ v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← Equiv.sum_comp (mpsSplitConfig hM k).symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mpsSliceBlock_ofLp, mpsEmbedLocalOp_ofLp, Equiv.apply_symm_apply]

private lemma mpsEmbedLocalOp_isSymmetric {g L M : ℕ} (hM : L + 1 ≤ M) (k : ZMod M)
    {P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →L[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g)}
    (hP : (P : EuclideanSpace ℂ (Fin (L + 1) → Fin g) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (L + 1) → Fin g)).IsSymmetric) :
    (mpsEmbedLocalOp hM k P : EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin M → Fin g)).IsSymmetric := by
  intro ψ φ
  change inner ℂ (mpsEmbedLocalOp hM k P ψ) φ = inner ℂ ψ (mpsEmbedLocalOp hM k P φ)
  rw [inner_mpsEmbedLocalOp_left, inner_mpsEmbedLocalOp]
  exact Finset.sum_congr rfl fun v _ ↦ hP (mpsSliceBlock hM k ψ v) (mpsSliceBlock hM k φ v)

/-- The `(L + 1)`-local frustration-free parent Hamiltonian on a periodic ring of `M ≥ L + 1`
sites: `H = ∑_{k ∈ ℤ/Mℤ} P_{k, ..., k + L}`. -/
def mpsParentHamiltonian {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hM : L + 1 ≤ M) :
    EuclideanSpace ℂ (Fin M → Fin g) →L[ℂ] EuclideanSpace ℂ (Fin M → Fin g) :=
  have : NeZero M := ⟨by omega⟩
  ∑ k : ZMod M, mpsEmbedLocalOp hM k (mpsLocalInteractionProj A L)

theorem mpsParentHamiltonian_def {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hM : L + 1 ≤ M) :
    mpsParentHamiltonian A hM =
      have : NeZero M := ⟨by omega⟩
      ∑ k : ZMod M, mpsEmbedLocalOp hM k (mpsLocalInteractionProj A L) := rfl

/-- The parent Hamiltonian `mpsParentHamiltonian A hM` is Hermitian (self-adjoint). -/
theorem mpsParentHamiltonian_isSymmetric {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hM : L + 1 ≤ M) :
    (mpsParentHamiltonian A hM : EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin M → Fin g)).IsSymmetric := by
  have : NeZero M := ⟨by omega⟩
  have := (mpsRangeSubmodule A (L + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
  have : (mpsRangeSubmodule A (L + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  intro ψ φ
  change inner ℂ (mpsParentHamiltonian A hM ψ) φ = inner ℂ ψ (mpsParentHamiltonian A hM φ)
  simp only [mpsParentHamiltonian, sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mpsLocalInteractionProj]
  exact mpsEmbedLocalOp_isSymmetric hM k (mpsRangeSubmodule A (L + 1))ᗮ.starProjection_isSymmetric
    ψ φ

private theorem re_inner_mpsEmbedLocalProj_eq_sum_normSq {g n L M : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hM : L + 1 ≤ M) (k : ZMod M)
    (ψ : EuclideanSpace ℂ (Fin M → Fin g)) :
    RCLike.re (inner ℂ ψ (mpsEmbedLocalOp hM k (mpsLocalInteractionProj A L) ψ)) =
      ∑ v : MpsRestSite M L hM k → Fin g,
        have := (mpsRangeSubmodule A (L + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
        have : (mpsRangeSubmodule A (L + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
        ‖(mpsRangeSubmodule A (L + 1))ᗮ.orthogonalProjectionOnto
          (mpsSliceBlock hM k ψ v)‖ ^ 2 := by
  rw [inner_mpsEmbedLocalOp, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [mpsLocalInteractionProj]
  rw [← inner_conj_symm, RCLike.conj_re, Submodule.re_inner_starProjection_eq_normSq]

/-- The parent Hamiltonian `mpsParentHamiltonian A hM` is positive semidefinite. -/
theorem mpsParentHamiltonian_re_inner_nonneg {g n L M : ℕ}
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (hM : L + 1 ≤ M)
    (ψ : EuclideanSpace ℂ (Fin M → Fin g)) :
    0 ≤ RCLike.re (inner ℂ ψ (mpsParentHamiltonian A hM ψ)) := by
  have : NeZero M := ⟨by omega⟩
  simp only [mpsParentHamiltonian, sum_apply, inner_sum, map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [re_inner_mpsEmbedLocalProj_eq_sum_normSq]
  exact Finset.sum_nonneg fun v _ ↦ sq_nonneg _

private lemma wordProd_nat_congr {g n k₁ k₂ : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hk : k₁ = k₂) (f : ℕ → Fin g) :
    wordProd A (fun t : Fin k₁ ↦ f t.1) = wordProd A (fun t : Fin k₂ ↦ f t.1) := by
  subst hk
  rfl

private lemma wordProd_ringWindow_split {g n M : ℕ} [NeZero M]
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (w : Fin M → Fin g) (k : ZMod M)
    (len₁ len₂ : ℕ) :
    wordProd A (fun t : Fin (len₁ + len₂) ↦ w (ringSite M k t.1)) =
      wordProd A (fun t : Fin len₁ ↦ w (ringSite M k t.1)) *
        wordProd A (fun t : Fin len₂ ↦ w (ringSite M (k + (len₁ : ZMod M)) t.1)) := by
  have hfn : (fun t : Fin (len₁ + len₂) ↦ w (ringSite M k t.1)) =
      Fin.append (fun t : Fin len₁ ↦ w (ringSite M k t.1))
        (fun t : Fin len₂ ↦ w (ringSite M (k + (len₁ : ZMod M)) t.1)) := by
    ext t
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
    · simp
    · simp [ringSite_add_left]
  rw [hfn, wordProd_append]

private lemma wordProd_ringWindow_M_eq_conj {g n M : ℕ} [NeZero M]
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) (w : Fin M → Fin g) (k : ZMod M) :
    (wordProd A (fun t : Fin M ↦ w (ringSite M k t.1))).trace = (wordProd A w).trace := by
  have hk_lt : k.val < M := ZMod.val_lt k
  have hM_split : M = (M - k.val) + k.val := (Nat.sub_add_cancel (le_of_lt hk_lt)).symm
  rw [wordProd_nat_congr A hM_split (fun m ↦ w (ringSite M k m)),
    wordProd_ringWindow_split, Matrix.trace_mul_comm]
  have h1 : (fun t : Fin k.val ↦ w (ringSite M (k + ((M - k.val : ℕ) : ZMod M)) t.1)) =
      fun t : Fin k.val ↦ w ⟨t.1, Nat.lt_trans t.2 hk_lt⟩ := by
    ext t
    congr 1
    ext
    have hsum : k + ((M - k.val : ℕ) : ZMod M) = (0 : ZMod M) := by
      have hk_cast : ((k.val : ℕ) : ZMod M) = k := ZMod.natCast_zmod_val k
      calc
        k + ((M - k.val : ℕ) : ZMod M) = ((k.val : ℕ) : ZMod M) + ((M - k.val : ℕ) : ZMod M) := by
          rw [hk_cast]
        _ = ((k.val + (M - k.val) : ℕ) : ZMod M) := by rw [Nat.cast_add]
        _ = (M : ZMod M) := by rw [Nat.add_sub_of_le (le_of_lt hk_lt)]
        _ = 0 := ZMod.natCast_self M
    simp [ringSite, hsum, Nat.mod_eq_of_lt (Nat.lt_trans t.2 hk_lt)]
  have h2 : (fun t : Fin (M - k.val) ↦ w (ringSite M k t.1)) =
      fun t : Fin (M - k.val) ↦ w ⟨k.val + t.1, by omega⟩ := by
    ext t
    congr 1
    ext
    have hlt : k.val + t.1 < M := by omega
    simp [ringSite, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [h1, h2]
  have hw : (fun t : Fin (k.val + (M - k.val)) ↦ w ⟨t.1, by omega⟩) =
      Fin.append (fun t : Fin k.val ↦ w ⟨t.1, Nat.lt_trans t.2 hk_lt⟩)
        (fun t : Fin (M - k.val) ↦ w ⟨k.val + t.1, by omega⟩) := by
    funext s
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) s
    · simp
    · simp
  have hprod_w : wordProd A w =
      wordProd A (fun t : Fin (k.val + (M - k.val)) ↦ w ⟨t.1, by omega⟩) := by
    have hpad : w = fun t : Fin M ↦ if hm : t.1 < M then w ⟨t.1, hm⟩ else w ⟨0, by omega⟩ := by
      funext s
      split_ifs with h
      · rfl
      · exact absurd s.2 h
    conv_lhs => rw [hpad]
    rw [wordProd_nat_congr A hM_split (fun m ↦ if hm : m < M then w ⟨m, hm⟩ else w ⟨0, by omega⟩),
      wordProd_nat_congr A (Nat.add_comm (M - k.val) k.val)
        (fun m ↦ if hm : m < M then w ⟨m, hm⟩ else w ⟨0, by omega⟩)]
    congr 1
    funext t
    split_ifs with h
    · rfl
    · exact absurd (show t.1 < M by omega) h
  rw [hprod_w, hw, wordProd_append]

private lemma trailingSite_not_mem_range {M L : ℕ} [NeZero M] (hM : L + 1 ≤ M) (k : ZMod M)
    (t : Fin (M - (L + 1))) :
    ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1 ∉ Set.range (mpsSiteBlock M L hM k) := by
  rintro ⟨s, hs⟩
  rw [ringSite_add_left] at hs
  have heq := ringSite_inj_of_lt k (by omega) (by omega) hs
  have hs_val : (mpsSiteBlock M L hM k s).1 = (ringSite M k s.1).1 := rfl
  omega

private lemma sliceBlock_mpsStateVec_mem {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hM : L + 1 ≤ M) (k : ZMod M) (v : MpsRestSite M L hM k → Fin g) :
    mpsSliceBlock hM k (mpsStateVec (M := M) A) v ∈ mpsRangeSubmodule A (L + 1) := by
  have : NeZero M := ⟨by omega⟩
  rw [mem_mpsRangeSubmodule_iff]
  let Y : Matrix (Fin n) (Fin n) ℂ :=
    wordProd A (fun t : Fin (M - (L + 1)) ↦
      v ⟨ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1, trailingSite_not_mem_range hM k t⟩)
  refine ⟨Y, ?_⟩
  ext u
  rw [mpsGamma_apply, mpsSliceBlock_ofLp, mpsStateVec_ofLp, mpsState_apply]
  let w : Fin M → Fin g := (mpsSplitConfig hM k).symm (u, v)
  have hw_block : (fun t : Fin (L + 1) ↦ w (ringSite M k t.1)) = u := by
    funext t
    exact congr_fun (congr_arg Prod.fst ((mpsSplitConfig hM k).apply_symm_apply (u, v))) t
  have hw_rest : (fun t : Fin (M - (L + 1)) ↦ w (ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1)) =
      fun t : Fin (M - (L + 1)) ↦
        v ⟨ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1, trailingSite_not_mem_range hM k t⟩ := by
    funext t
    exact congr_fun (congr_arg Prod.snd ((mpsSplitConfig hM k).apply_symm_apply (u, v)))
      ⟨ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1, trailingSite_not_mem_range hM k t⟩
  have hM_split : M = (L + 1) + (M - (L + 1)) := (Nat.add_sub_of_le hM).symm
  rw [← wordProd_ringWindow_M_eq_conj A w k,
    wordProd_nat_congr A hM_split (fun m ↦ w (ringSite M k m)),
    wordProd_ringWindow_split, hw_block, hw_rest, Matrix.trace_mul_comm]

/-- The parent Hamiltonian `mpsParentHamiltonian A hM` annihilates `mpsStateVec A`. -/
theorem mpsParentHamiltonian_mpsStateVec {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hM : L + 1 ≤ M) :
    mpsParentHamiltonian A hM (mpsStateVec (M := M) A) = 0 := by
  have : NeZero M := ⟨by omega⟩
  have := (mpsRangeSubmodule A (L + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
  have : (mpsRangeSubmodule A (L + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  simp only [mpsParentHamiltonian, sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  ext w
  rw [mpsEmbedLocalOp_ofLp]
  have hmem := sliceBlock_mpsStateVec_mem A hM k ((mpsSplitConfig hM k w).2)
  rw [mpsLocalInteractionProj, Submodule.starProjection_orthogonal_apply_eq_zero hmem]
  rfl

private lemma groundState_local_mem {g n L M : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ)
    (hM : L + 1 ≤ M) {ψ : EuclideanSpace ℂ (Fin M → Fin g)}
    (hψ : mpsParentHamiltonian A hM ψ = 0) (k : ZMod M) (v : MpsRestSite M L hM k → Fin g) :
    mpsSliceBlock hM k ψ v ∈ mpsRangeSubmodule A (L + 1) := by
  have : NeZero M := ⟨by omega⟩
  have := (mpsRangeSubmodule A (L + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
  have : (mpsRangeSubmodule A (L + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
  have hinner0 : RCLike.re (inner ℂ ψ (mpsParentHamiltonian A hM ψ)) = 0 := by
    rw [hψ, inner_zero_right, map_zero]
  simp only [mpsParentHamiltonian, sum_apply, inner_sum, map_sum] at hinner0
  have hk0 : RCLike.re (inner ℂ ψ (mpsEmbedLocalOp hM k (mpsLocalInteractionProj A L) ψ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ by
      rw [re_inner_mpsEmbedLocalProj_eq_sum_normSq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hinner0 k (Finset.mem_univ k)
  rw [re_inner_mpsEmbedLocalProj_eq_sum_normSq] at hk0
  have hv0 :
      ‖(mpsRangeSubmodule A (L + 1))ᗮ.orthogonalProjectionOnto
        (mpsSliceBlock hM k ψ v)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk0 v (Finset.mem_univ v)
  have hproj0 :
      (mpsRangeSubmodule A (L + 1))ᗮ.starProjection (mpsSliceBlock hM k ψ v) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero, ← norm_eq_zero]
    exact sq_eq_zero_iff.mp hv0
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hproj0
  exact hproj0

private def patchRange {g M : ℕ} [NeZero M] (k : ZMod M) (len : ℕ)
    (w : Fin M → Fin g) (u : Fin len → Fin g) (s : Fin M) : Fin g := by
  classical
  exact if hs : ∃ j : Fin len, ringSite M k j.1 = s then u (Classical.choose hs) else w s

private lemma patchRange_apply_of_lt {g M : ℕ} [NeZero M] (k : ZMod M) {len : ℕ} (hlen : len ≤ M)
    (w : Fin M → Fin g) (u : Fin len → Fin g) (j : Fin len) :
    patchRange k len w u (ringSite M k j.1) = u j := by
  classical
  dsimp [patchRange]
  split_ifs with hs'
  · congr 1
    exact Fin.ext (ringSite_inj_of_lt k (by omega) (by omega) (Classical.choose_spec hs'))
  · exfalso
    exact hs' ⟨j, rfl⟩

private lemma patchRange_apply_of_not_mem {g M : ℕ} [NeZero M] (k : ZMod M) {len : ℕ}
    (w : Fin M → Fin g) (u : Fin len → Fin g) {s : Fin M}
    (hs : ∀ j : Fin len, ringSite M k j.1 ≠ s) :
    patchRange k len w u s = w s := by
  classical
  dsimp [patchRange]
  split_ifs with hs'
  · rcases hs' with ⟨j, hj⟩
    exact absurd hj (hs j)
  · rfl

private lemma matrix_eq_scalar_of_comm_wordSpan_top {n g L : ℕ} (hn : 1 ≤ n)
    {A : Fin g → Matrix (Fin n) (Fin n) ℂ} (htop : wordSpan A L = ⊤)
    {C : Matrix (Fin n) (Fin n) ℂ} (hcomm : ∀ j : Fin g, C * A j = A j * C) :
    ∃ c : ℂ, C = c • 1 := by
  classical
  have hcomm_word : ∀ (k : ℕ) (w : Fin k → Fin g), C * wordProd A w = wordProd A w * C := by
    intro k
    induction k with
    | zero => intro w; simp [wordProd_zero]
    | succ k ih =>
      intro w
      rw [wordProd_succ, ← mul_assoc, hcomm (w 0), mul_assoc, ih (fun i ↦ w i.succ), ← mul_assoc]
  have hcomm_all : ∀ Z : Matrix (Fin n) (Fin n) ℂ, C * Z = Z * C := by
    intro Z
    have hmem : Z ∈ wordSpan A L := htop ▸ Submodule.mem_top
    rw [wordSpan_def] at hmem
    induction hmem using Submodule.span_induction with
    | mem _ hw => rcases hw with ⟨w, rfl⟩; exact hcomm_word L w
    | zero => simp
    | add _ _ _ _ iha ihb => rw [mul_add, add_mul, iha, ihb]
    | smul a _ _ ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨C i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsingle := congr_fun (congr_fun (hcomm_all (Matrix.single i₀ i (1 : ℂ))) i₀) i
    simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using hsingle.symm
  · have hsingle := congr_fun (congr_fun (hcomm_all (Matrix.single j j (1 : ℂ))) i) j
    have hL : (C * Matrix.single j j (1 : ℂ)) i j = C i j := by
      simp [Matrix.mul_apply, Matrix.single_apply]
    have hR : (Matrix.single j j (1 : ℂ) * C) i j = 0 := by
      simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd h1.symm hij
      · exact zero_mul _
      · exact zero_mul _
    rw [hL, hR] at hsingle
    simp [Matrix.smul_apply, hij, hsingle]

/-- **Parent Hamiltonian Uniqueness**: when `1 ≤ n`, `1 ≤ L`, `L + 1 ≤ M`, and `Γ_L` is
injective, the kernel of `mpsParentHamiltonian A hM` on a periodic ring of `M` sites is the
1-dimensional subspace spanned by `mpsStateVec A`. -/
theorem mps_unique_ground_state_of_injective {g n L M : ℕ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hM : L + 1 ≤ M) {A : Fin g → Matrix (Fin n) (Fin n) ℂ}
    (hinj : Function.Injective (mpsGamma (L := L) A)) :
    LinearMap.ker (mpsParentHamiltonian A hM : EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin M → Fin g)) = Submodule.span ℂ {mpsStateVec (M := M) A} := by
  have : NeZero M := ⟨by omega⟩
  apply le_antisymm _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mpsParentHamiltonian_mpsStateVec A hM))
  intro ψ hψ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hψ
  rcases isEmpty_or_nonempty (Fin g) with hemp | ⟨⟨a₀⟩⟩
  · have hemp' : IsEmpty (Fin M → Fin g) := ⟨fun w ↦ hemp.false (w ⟨0, by omega⟩)⟩
    have h0 : ψ = 0 := Subsingleton.elim ψ 0
    rw [h0]
    exact Submodule.zero_mem _
  have hexY : ∀ (k : ZMod M) (v : MpsRestSite M L hM k → Fin g),
      ∃ Y : Matrix (Fin n) (Fin n) ℂ,
        ∀ u : Fin (L + 1) → Fin g,
          ψ.ofLp ((mpsSplitConfig hM k).symm (u, v)) = (Y * wordProd A u).trace := by
    intro k v
    obtain ⟨Y, hY⟩ := (mem_mpsRangeSubmodule_iff A _).mp (groundState_local_mem A hM hψ k v)
    refine ⟨Y, fun u ↦ ?_⟩
    exact (congr_fun hY u).symm
  choose Yraw hYraw using hexY
  let Y : ZMod M → (Fin M → Fin g) → Matrix (Fin n) (Fin n) ℂ :=
    fun k w ↦ Yraw k (fun r ↦ w r.1)
  have hY_dep : ∀ (k : ZMod M) (w₁ w₂ : Fin M → Fin g),
      (∀ r : MpsRestSite M L hM k, w₁ r.1 = w₂ r.1) → Y k w₁ = Y k w₂ := by
    intro k w₁ w₂ hw
    dsimp [Y]
    congr 1
    exact funext hw
  have hψ_Y : ∀ (k : ZMod M) (w : Fin M → Fin g),
      ψ.ofLp w = (Y k w * wordProd A (fun t : Fin (L + 1) ↦ w (ringSite M k t.1))).trace := by
    intro k w
    have hsplit :
        (mpsSplitConfig hM k).symm ((mpsSplitConfig hM k w).1, (mpsSplitConfig hM k w).2) = w :=
      (mpsSplitConfig hM k).symm_apply_apply w
    have h := hYraw k (fun r ↦ w r.1) (fun t : Fin (L + 1) ↦ w (ringSite M k t.1))
    change ψ.ofLp
      ((mpsSplitConfig hM k).symm ((mpsSplitConfig hM k w).1, (mpsSplitConfig hM k w).2)) = _ at h
    rw [hsplit] at h
    exact h
  have hY_step : ∀ (k : ZMod M) (w : Fin M → Fin g),
      Y k w * A (w (ringSite M k 0)) = A (w (ringSite M k (L + 1))) * Y (k + 1) w := by
    intro k w
    apply hinj
    ext u
    simp only [mpsGamma_apply]
    let w' : Fin M → Fin g := patchRange (k + 1) L w u
    have hw'_overlap : ∀ j : Fin L, w' (ringSite M k (j.1 + 1)) = u j := by
      intro j
      rw [← ringSite_succ_left]
      exact patchRange_apply_of_lt (k + 1) (by omega) w u j
    have hw'_0 : w' (ringSite M k 0) = w (ringSite M k 0) := by
      refine patchRange_apply_of_not_mem (k + 1) w u fun j hj ↦ ?_
      rw [ringSite_succ_left] at hj
      have heq := ringSite_inj_of_lt k (by omega) (by omega) hj
      omega
    have hw'_L1 : w' (ringSite M k (L + 1)) = w (ringSite M k (L + 1)) := by
      refine patchRange_apply_of_not_mem (k + 1) w u fun j hj ↦ ?_
      rw [ringSite_succ_left] at hj
      rcases Nat.lt_or_eq_of_le hM with hlt | heqM
      · have heq := ringSite_inj_of_lt k (by omega) hlt hj
        omega
      · have hmod : ringSite M k (L + 1) = ringSite M k 0 := by
          rw [← Nat.zero_add (L + 1), heqM, ringSite_add_mod]
        rw [hmod] at hj
        have heq := ringSite_inj_of_lt k (by omega) (by omega) hj
        omega
    have hYk : Y k w' = Y k w := by
      refine hY_dep k w' w fun r ↦ ?_
      refine patchRange_apply_of_not_mem (k + 1) w u fun j hj ↦ r.2 ?_
      rw [ringSite_succ_left] at hj
      exact ⟨⟨j.1 + 1, by omega⟩, hj⟩
    have hYk1 : Y (k + 1) w' = Y (k + 1) w := by
      refine hY_dep (k + 1) w' w fun r ↦ ?_
      refine patchRange_apply_of_not_mem (k + 1) w u fun j hj ↦ r.2 ?_
      exact ⟨⟨j.1, by omega⟩, hj⟩
    have hleft : ψ.ofLp w' = ((Y k w * A (w (ringSite M k 0))) * wordProd A u).trace := by
      rw [hψ_Y k w', hYk]
      have hprod : wordProd A (fun t : Fin (L + 1) ↦ w' (ringSite M k t.1)) =
          A (w (ringSite M k 0)) * wordProd A u := by
        rw [wordProd_succ]
        have h0' : w' (ringSite M k (0 : Fin (L + 1)).1) = w (ringSite M k 0) := hw'_0
        have htail : (fun j : Fin L ↦ w' (ringSite M k j.succ.1)) = u := funext hw'_overlap
        rw [h0', htail]
      rw [hprod, mul_assoc]
    have hright : ψ.ofLp w' =
        ((A (w (ringSite M k (L + 1))) * Y (k + 1) w) * wordProd A u).trace := by
      rw [hψ_Y (k + 1) w', hYk1]
      have hprod : wordProd A (fun t : Fin (L + 1) ↦ w' (ringSite M (k + 1) t.1)) =
          wordProd A u * A (w (ringSite M k (L + 1))) := by
        have hsnoc : (fun t : Fin (L + 1) ↦ w' (ringSite M (k + 1) t.1)) =
            Fin.snoc u (w (ringSite M k (L + 1))) := by
          funext t
          cases t using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, ringSite_succ_left, Fin.val_last]
            exact hw'_L1
          | cast j =>
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]
            exact patchRange_apply_of_lt (k + 1) (by omega) w u j
        rw [hsnoc, wordProd_snoc]
      rw [hprod, ← mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    exact hleft.symm.trans hright
  have hY_iter : ∀ (q : ℕ) (k : ZMod M) (w : Fin M → Fin g),
      Y k w * wordProd A (fun t : Fin q ↦ w (ringSite M k t.1)) =
        wordProd A (fun t : Fin q ↦ w (ringSite M k (L + 1 + t.1))) * Y (k + (q : ZMod M)) w := by
    intro q
    induction q with
    | zero => intro k w; simp [wordProd_zero]
    | succ q ih =>
      intro k w
      have hsnoc1 : (fun t : Fin (q + 1) ↦ w (ringSite M k t.1)) =
          Fin.snoc (fun t : Fin q ↦ w (ringSite M k t.1)) (w (ringSite M k q)) := by
        ext t
        cases t using Fin.lastCases with
        | last => simp
        | cast j => simp
      have hsnoc2 : (fun t : Fin (q + 1) ↦ w (ringSite M k (L + 1 + t.1))) =
          Fin.snoc (fun t : Fin q ↦ w (ringSite M k (L + 1 + t.1)))
            (w (ringSite M k (L + 1 + q))) := by
        ext t
        cases t using Fin.lastCases with
        | last => simp
        | cast j => simp
      rw [hsnoc1, hsnoc2, wordProd_snoc, wordProd_snoc, ← mul_assoc, ih k w, mul_assoc]
      have hst : Y (k + (q : ZMod M)) w * A (w (ringSite M k q)) =
          A (w (ringSite M k (L + 1 + q))) * Y (k + ((q + 1 : ℕ) : ZMod M)) w := by
        have h0 := hY_step (k + (q : ZMod M)) w
        rw [ringSite_add_left, Nat.add_zero, ringSite_add_left,
          show q + (L + 1) = L + 1 + q by omega] at h0
        have hcast : k + (q : ZMod M) + 1 = k + ((q + 1 : ℕ) : ZMod M) := by
          rw [add_assoc, ← Nat.cast_add_one]
        rw [hcast] at h0
        exact h0
      rw [hst, mul_assoc]
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ wordSpan A L := by
    rw [(injective_mpsGamma_iff_wordSpan_eq_top A).mp hinj]
    exact Submodule.mem_top
  rw [wordSpan_def, Submodule.mem_span_range_iff_exists_fun] at h1_mem
  obtain ⟨c, hc⟩ := h1_mem
  let d : ℕ := M - (L + 1)
  have hfactor : ∀ s : ℕ, s ≤ d →
      ∃ Z : ZMod M → (Fin M → Fin g) → Matrix (Fin n) (Fin n) ℂ,
        (∀ (k : ZMod M) (w : Fin M → Fin g),
          Y k w = wordProd A (fun t : Fin s ↦ w (ringSite M k (L + 1 + t.1))) * Z k w) ∧
        (∀ (k : ZMod M) (w₁ w₂ : Fin M → Fin g),
          (∀ j : ℕ, s ≤ j → j < d →
            w₁ (ringSite M k (L + 1 + j)) = w₂ (ringSite M k (L + 1 + j))) →
          Z k w₁ = Z k w₂) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hsd
      cases s with
      | zero =>
        refine ⟨Y, fun k w ↦ by simp [wordProd_zero], fun k w₁ w₂ hagree ↦ ?_⟩
        refine hY_dep k w₁ w₂ fun r ↦ ?_
        have hrem : ∃ j : ℕ, j < d ∧ r.1 = ringSite M k (L + 1 + j) := by
          have hk_val : (k.val + (M - k.val)) % M = 0 := by
            rw [Nat.add_sub_of_le (le_of_lt (ZMod.val_lt k)), Nat.mod_self]
          let m : ℕ := (r.1.1 + (M - k.val)) % M
          have hm_lt : m < M := Nat.mod_lt _ (by omega)
          have hsite : ringSite M k m = r.1 := by
            ext
            simp only [ringSite, ZMod.val_add, ZMod.val_natCast, m]
            have hmod1 : (k.val + (r.1.1 + (M - k.val)) % M) % M =
                (k.val + (r.1.1 + (M - k.val))) % M := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hmod2 : (r.1.1 + (k.val + (M - k.val)) % M) % M =
                (r.1.1 + (k.val + (M - k.val))) % M := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.mod_mod, hmod1,
              show k.val + (r.1.1 + (M - k.val)) = r.1.1 + (k.val + (M - k.val)) by omega,
              ← hmod2, hk_val, Nat.add_zero, Nat.mod_eq_of_lt r.1.2]
          have hm_ge : L + 1 ≤ m := by
            by_contra hlt
            exact r.2 ⟨⟨m, by omega⟩, hsite⟩
          exact ⟨m - (L + 1), by omega, by rw [show L + 1 + (m - (L + 1)) = m by omega, hsite]⟩
        rcases hrem with ⟨j, hjd, hr_eq⟩
        rw [hr_eq]
        exact hagree j (Nat.zero_le j) hjd
      | succ s' =>
        let q : ℕ := min (s' + 1) L
        let r : ℕ := (s' + 1) - q
        have hq1 : 1 ≤ q := Nat.le_min.mpr ⟨by omega, hL1⟩
        have hqL : q ≤ L := Nat.min_le_right _ _
        have hqr : q + r = s' + 1 := by omega
        obtain ⟨Zr, hZr_prod, hZr_loc⟩ := ih r (by omega) (by omega)
        let Zs : ZMod M → (Fin M → Fin g) → Matrix (Fin n) (Fin n) ℂ := fun k w ↦
          ∑ u : Fin L → Fin g,
            c u • (Zr (k + (q : ZMod M)) (patchRange k L w u) *
              wordProd A (fun t : Fin (L - q) ↦ u ⟨q + t.1, by omega⟩))
        refine ⟨Zs, fun k w ↦ ?_, fun k w₁ w₂ hagree ↦ ?_⟩
        · have hterm : ∀ u : Fin L → Fin g,
              Y k w * wordProd A u =
                wordProd A (fun t : Fin (s' + 1) ↦ w (ringSite M k (L + 1 + t.1))) *
                  (Zr (k + (q : ZMod M)) (patchRange k L w u) *
                    wordProd A (fun t : Fin (L - q) ↦ u ⟨q + t.1, by omega⟩)) := by
            intro u
            let wu : Fin M → Fin g := patchRange k L w u
            have hYwu : Y k wu = Y k w := by
              refine hY_dep k wu w fun rem ↦ ?_
              refine patchRange_apply_of_not_mem k w u fun j hj ↦ rem.2 ?_
              exact ⟨⟨j.1, by omega⟩, hj⟩
            have hu_split : wordProd A u =
                wordProd A (fun t : Fin q ↦ wu (ringSite M k t.1)) *
                  wordProd A (fun t : Fin (L - q) ↦ u ⟨q + t.1, by omega⟩) := by
              have hL_eq : L = q + (L - q) := (Nat.add_sub_of_le hqL).symm
              have hfn : (fun t : Fin (q + (L - q)) ↦ u ⟨t.1, by omega⟩) =
                  Fin.append (fun t : Fin q ↦ wu (ringSite M k t.1))
                    (fun t : Fin (L - q) ↦ u ⟨q + t.1, by omega⟩) := by
                funext t
                refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
                · rw [Fin.append_left]
                  exact (patchRange_apply_of_lt k (by omega) w u ⟨a.1, by omega⟩).symm
                · simp [Fin.append_right]
              have hu_pad : u = fun t : Fin L ↦
                  if hm : t.1 < L then u ⟨t.1, hm⟩ else u ⟨0, by omega⟩ := by
                ext t
                split_ifs with h
                · rfl
                · exact absurd t.2 h
              have hu_congr : wordProd A u =
                  wordProd A (fun t : Fin (q + (L - q)) ↦ u ⟨t.1, by omega⟩) := by
                conv_lhs => rw [hu_pad]
                rw [wordProd_nat_congr A hL_eq
                  (fun m ↦ if hm : m < L then u ⟨m, hm⟩ else u ⟨0, by omega⟩)]
                congr 1
                ext t
                split_ifs with h
                · rfl
                · exact absurd (show t.1 < L by omega) h
              rw [hu_congr, hfn, wordProd_append]
            rw [← hYwu, hu_split, ← mul_assoc, hY_iter q k wu, hZr_prod (k + (q : ZMod M)) wu]
            have hshift : (fun t : Fin r ↦ wu (ringSite M (k + (q : ZMod M)) (L + 1 + t.1))) =
                fun t : Fin r ↦ wu (ringSite M k (L + 1 + (q + t.1))) := by
              ext t
              rw [ringSite_add_left, show q + (L + 1 + t.1) = L + 1 + (q + t.1) by omega]
            rw [hshift]
            have hmerge :
                wordProd A (fun t : Fin q ↦ wu (ringSite M k (L + 1 + t.1))) *
                  wordProd A (fun t : Fin r ↦ wu (ringSite M k (L + 1 + (q + t.1)))) =
                wordProd A (fun t : Fin (q + r) ↦ wu (ringSite M k (L + 1 + t.1))) := by
              have hfn : (fun t : Fin (q + r) ↦ wu (ringSite M k (L + 1 + t.1))) =
                  Fin.append (fun t : Fin q ↦ wu (ringSite M k (L + 1 + t.1)))
                    (fun t : Fin r ↦ wu (ringSite M k (L + 1 + (q + t.1)))) := by
                ext t
                refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
                · simp
                · simp
              rw [hfn, wordProd_append]
            have hwu_clean : (fun t : Fin (q + r) ↦ wu (ringSite M k (L + 1 + t.1))) =
                fun t : Fin (q + r) ↦ w (ringSite M k (L + 1 + t.1)) := by
              funext t
              have ht : t.1 < q + r := t.2
              refine patchRange_apply_of_not_mem k w u fun j hj ↦ ?_
              have hj_lt : j.1 < M := by omega
              have ht_lt : L + 1 + t.1 < M := by omega
              have heq := ringSite_inj_of_lt k hj_lt ht_lt hj
              omega
            rw [← mul_assoc, ← mul_assoc, hmerge, hwu_clean,
              wordProd_nat_congr A hqr (fun m ↦ w (ringSite M k (L + 1 + m))), mul_assoc]
          calc
            Y k w = Y k w * 1 := (mul_one _).symm
            _ = Y k w * ∑ u : Fin L → Fin g, c u • wordProd A u := by rw [hc]
            _ = ∑ u : Fin L → Fin g, c u • (Y k w * wordProd A u) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [mul_smul_comm]
            _ = ∑ u : Fin L → Fin g, c u •
                  (wordProd A (fun t : Fin (s' + 1) ↦ w (ringSite M k (L + 1 + t.1))) *
                    (Zr (k + (q : ZMod M)) (patchRange k L w u) *
                      wordProd A (fun t : Fin (L - q) ↦ u ⟨q + t.1, by omega⟩))) := by
              refine Finset.sum_congr rfl fun u _ ↦ by rw [hterm u]
            _ = wordProd A (fun t : Fin (s' + 1) ↦ w (ringSite M k (L + 1 + t.1))) * Zs k w := by
              dsimp [Zs]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [mul_smul_comm]
        · dsimp [Zs]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 2
          refine hZr_loc (k + (q : ZMod M)) (patchRange k L w₁ u) (patchRange k L w₂ u)
            fun j hjr hjd ↦ ?_
          rw [ringSite_add_left, show q + (L + 1 + j) = L + 1 + (q + j) by omega]
          by_cases hqj : q + j < d
          · have h1 : patchRange k L w₁ u (ringSite M k (L + 1 + (q + j))) =
                w₁ (ringSite M k (L + 1 + (q + j))) := by
              refine patchRange_apply_of_not_mem k w₁ u fun i hi ↦ ?_
              have heq := ringSite_inj_of_lt k (by omega) (by omega) hi
              omega
            have h2 : patchRange k L w₂ u (ringSite M k (L + 1 + (q + j))) =
                w₂ (ringSite M k (L + 1 + (q + j))) := by
              refine patchRange_apply_of_not_mem k w₂ u fun i hi ↦ ?_
              have heq := ringSite_inj_of_lt k (by omega) (by omega) hi
              omega
            rw [h1, h2]
            exact hagree (q + j) (by omega) hqj
          · let m : ℕ := L + 1 + (q + j) - M
            have hm_lt : m < L := by omega
            have hshift : ringSite M k (L + 1 + (q + j)) = ringSite M k m := by
              rw [show L + 1 + (q + j) = m + M by omega, ringSite_add_mod]
            rw [hshift,
              patchRange_apply_of_lt k (by omega) w₁ u ⟨m, hm_lt⟩,
              patchRange_apply_of_lt k (by omega) w₂ u ⟨m, hm_lt⟩]
  obtain ⟨Zd, hZd_prod, hZd_loc⟩ := hfactor d le_rfl
  let wBase : Fin M → Fin g := fun _ ↦ a₀
  let C : ZMod M → Matrix (Fin n) (Fin n) ℂ := fun k ↦ Zd k wBase
  have hY_C : ∀ (k : ZMod M) (w : Fin M → Fin g),
      Y k w = wordProd A (fun t : Fin d ↦ w (ringSite M k (L + 1 + t.1))) * C k := by
    intro k w
    rw [hZd_prod k w]
    congr 1
    exact hZd_loc k w wBase fun j hjd1 hjd2 ↦ by omega
  have hψ_C : ∀ (k : ZMod M) (w : Fin M → Fin g),
      ψ.ofLp w = (C k * wordProd A (fun t : Fin M ↦ w (ringSite M k t.1))).trace := by
    intro k w
    rw [hψ_Y k w, hY_C k w]
    have hM_split : M = (L + 1) + d := (Nat.add_sub_of_le hM).symm
    have h2 : (fun t : Fin d ↦ w (ringSite M (k + ((L + 1 : ℕ) : ZMod M)) t.1)) =
        fun t : Fin d ↦ w (ringSite M k (L + 1 + t.1)) := by
      funext t
      rw [ringSite_add_left]
    rw [wordProd_nat_congr A hM_split (fun m ↦ w (ringSite M k m)),
      wordProd_ringWindow_split A w k (L + 1) d, h2, mul_assoc,
      Matrix.trace_mul_comm, ← mul_assoc]
  have hC_step : ∀ (k : ZMod M) (a : Fin g), C k * A a = A a * C (k + 1) := by
    intro k a
    have hM1_ge : L ≤ M - 1 := by omega
    have hinjM1 : Function.Injective (mpsGamma (L := M - 1) A) :=
      injective_mpsGamma_of_injective_of_le hL1 hM1_ge hinj
    apply hinjM1
    ext u
    simp only [mpsGamma_apply]
    have hM_split' : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ M)).symm
    let uFull : Fin ((M - 1) + 1) → Fin g := Fin.cons a u
    let w : Fin M → Fin g := patchRange k ((M - 1) + 1) wBase uFull
    have hw0 : w (ringSite M k 0) = a := by
      have h0 := patchRange_apply_of_lt k (by omega) wBase uFull 0
      simpa [uFull] using h0
    have hw_tail : (fun t : Fin (M - 1) ↦ w (ringSite M (k + 1) t.1)) = u := by
      funext t
      rw [ringSite_succ_left]
      exact patchRange_apply_of_lt k (by omega) wBase uFull ⟨t.1 + 1, by omega⟩
    have hM_split : M = 1 + (M - 1) := (Nat.add_sub_of_le (by omega : 1 ≤ M)).symm
    have hrot_k : wordProd A (fun t : Fin M ↦ w (ringSite M k t.1)) = A a * wordProd A u := by
      rw [wordProd_nat_congr A hM_split (fun m ↦ w (ringSite M k m)),
        wordProd_ringWindow_split A w k 1 (M - 1), wordProd_succ, wordProd_zero, mul_one]
      have h0' : w (ringSite M k (0 : Fin 1).1) = a := hw0
      have h1' : (fun t : Fin (M - 1) ↦ w (ringSite M (k + ((1 : ℕ) : ZMod M)) t.1)) = u := by
        simpa only [Nat.cast_one] using hw_tail
      rw [h0', h1']
    have hrot_k1 : wordProd A (fun t : Fin M ↦ w (ringSite M (k + 1) t.1)) =
        wordProd A u * A a := by
      rw [wordProd_nat_congr A hM_split' (fun m ↦ w (ringSite M (k + 1) m)),
        wordProd_ringWindow_split A w (k + 1) (M - 1) 1, hw_tail, wordProd_succ, wordProd_zero,
        mul_one]
      have hlast : w (ringSite M (k + 1 + ((M - 1 : ℕ) : ZMod M)) (0 : Fin 1).1) = a := by
        rw [Fin.val_zero, ringSite_add_left, Nat.add_zero, ringSite_succ_left,
          show M - 1 + 1 = 0 + M by omega, ringSite_add_mod, hw0]
      rw [hlast]
    have h1 := hψ_C k w
    have h2 := hψ_C (k + 1) w
    rw [hrot_k, ← mul_assoc] at h1
    rw [hrot_k1, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc] at h2
    exact h1.symm.trans h2
  have hC_iter : ∀ (q : ℕ) (k : ZMod M) (u : Fin q → Fin g),
      C k * wordProd A u = wordProd A u * C (k + (q : ZMod M)) := by
    intro q
    induction q with
    | zero => intro k u; simp [wordProd_zero]
    | succ q ih =>
      intro k u
      rw [wordProd_succ, ← mul_assoc, hC_step k (u 0), mul_assoc, ih (k + 1) (fun i ↦ u i.succ),
        ← mul_assoc, Nat.cast_add_one]
      congr 2
      ring
  have hC_eq_pred : ∀ k : ZMod M, C k = C (k + ((M - 1 : ℕ) : ZMod M)) := by
    intro k
    have hM1_top : wordSpan A (M - 1) = ⊤ :=
      wordSpan_eq_top_of_ge hL1 ((injective_mpsGamma_iff_wordSpan_eq_top A).mp hinj) (by omega)
    have h1_mem' : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ wordSpan A (M - 1) :=
      hM1_top ▸ Submodule.mem_top
    rw [wordSpan_def, Submodule.mem_span_range_iff_exists_fun] at h1_mem'
    obtain ⟨c', hc'⟩ := h1_mem'
    calc
      C k = C k * 1 := (mul_one _).symm
      _ = C k * ∑ u : Fin (M - 1) → Fin g, c' u • wordProd A u := by rw [hc']
      _ = ∑ u : Fin (M - 1) → Fin g, c' u • (C k * wordProd A u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ mul_smul_comm _ _ _
      _ = ∑ u : Fin (M - 1) → Fin g, c' u • (wordProd A u * C (k + ((M - 1 : ℕ) : ZMod M))) := by
        refine Finset.sum_congr rfl fun u _ ↦ by rw [hC_iter (M - 1) k u]
      _ = (∑ u : Fin (M - 1) → Fin g, c' u • wordProd A u) * C (k + ((M - 1 : ℕ) : ZMod M)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ (smul_mul_assoc _ _ _).symm
      _ = 1 * C (k + ((M - 1 : ℕ) : ZMod M)) := by rw [hc']
      _ = C (k + ((M - 1 : ℕ) : ZMod M)) := one_mul _
  have hC1_eq_C0 : C 1 = C 0 := by
    have h := hC_eq_pred 1
    have hsum : (1 : ZMod M) + ((M - 1 : ℕ) : ZMod M) = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (by omega : 1 ≤ M), ZMod.natCast_self]
    rwa [hsum] at h
  have hC0_comm : ∀ a : Fin g, C 0 * A a = A a * C 0 := by
    intro a
    rw [hC_step 0 a, zero_add, hC1_eq_C0]
  obtain ⟨α, hα⟩ := matrix_eq_scalar_of_comm_wordSpan_top hn
    ((injective_mpsGamma_iff_wordSpan_eq_top A).mp hinj) hC0_comm
  rw [Submodule.mem_span_singleton]
  refine ⟨α, ?_⟩
  ext w
  rw [PiLp.smul_apply, smul_eq_mul, mpsStateVec_ofLp, mpsState_apply, hψ_C 0 w, hα,
    smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have h0_id : (fun t : Fin M ↦ w (ringSite M 0 t.1)) = w := by
    ext t
    congr 1
    ext
    simp [ringSite, Nat.mod_eq_of_lt t.2]
  rw [h0_id]

private lemma trace_fin_one' (X : Matrix (Fin 1) (Fin 1) ℂ) : X.trace = X 0 0 :=
  Finset.sum_singleton _ _

private lemma mul_fin_one' (X Y : Matrix (Fin 1) (Fin 1) ℂ) : (X * Y) 0 0 = X 0 0 * Y 0 0 :=
  Finset.sum_singleton _ _

private lemma unique_ground_state_one_dim_of_ne_zero {g M : ℕ} (hM : 1 ≤ M)
    {A : Fin g → Matrix (Fin 1) (Fin 1) ℂ} (hA : A ≠ 0) :
    mpsStateVec (M := M) A ≠ 0 ∧
      LinearMap.ker (mpsParentHamiltonian A (L := 0) hM : EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin M → Fin g)) = Submodule.span ℂ {mpsStateVec (M := M) A} := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin g, A j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (funext hall)
  have hj0 : (A j₀) 0 0 ≠ 0 := fun h0 ↦ hj₀ (by ext a b; fin_cases a; fin_cases b; exact h0)
  let w₀ : Fin M → Fin g := fun _ ↦ j₀
  have hpow : ∀ m : ℕ, (wordProd A (fun _ : Fin m ↦ j₀)) 0 0 = ((A j₀) 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp [wordProd_zero]
    | succ m ih =>
      rw [wordProd_succ, mul_fin_one', ih, pow_succ']
  have hstate_w0 : mpsState (L := M) A w₀ = ((A j₀) 0 0) ^ M := by
    rw [mpsState_apply, trace_fin_one']
    exact hpow M
  have hstate_ne : mpsStateVec (M := M) A ≠ 0 := by
    rw [mpsStateVec_ne_zero_iff]
    intro h0
    have hw := congr_fun h0 w₀
    rw [hstate_w0, Pi.zero_apply] at hw
    exact pow_ne_zero M hj0 hw
  refine ⟨hstate_ne, le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mpsParentHamiltonian_mpsStateVec A hM))⟩
  intro ψ hψ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hψ
  have hsite_ratio : ∀ (k : ZMod M) (w : Fin M → Fin g),
      ψ.ofLp w = ((A (w (ringSite M k 0))) 0 0 / (A j₀) 0 0) *
        ψ.ofLp (patchRange k 1 w (fun _ ↦ j₀)) := by
    intro k w
    obtain ⟨X, hX⟩ := (mem_mpsRangeSubmodule_iff A _).mp
      (groundState_local_mem A hM hψ k ((mpsSplitConfig hM k w).2))
    have hsplit_w :
        (mpsSplitConfig hM k).symm ((mpsSplitConfig hM k w).1, (mpsSplitConfig hM k w).2) = w :=
      (mpsSplitConfig hM k).symm_apply_apply w
    have hw_eval := congr_fun hX ((mpsSplitConfig hM k w).1)
    rw [mpsSliceBlock_ofLp, hsplit_w, mpsGamma_apply, trace_fin_one', mul_fin_one'] at hw_eval
    have hw_prod :
        (wordProd A ((mpsSplitConfig hM k w).1)) 0 0 = (A (w (ringSite M k 0))) 0 0 := by
      simp [mpsSplitConfig, mpsSiteBlock, wordProd_succ, wordProd_zero]
    rw [hw_prod] at hw_eval
    let w' : Fin M → Fin g := patchRange k 1 w (fun _ ↦ j₀)
    have hrest_eq : (mpsSplitConfig hM k w').2 = (mpsSplitConfig hM k w).2 := by
      funext r
      exact patchRange_apply_of_not_mem k w (fun _ ↦ j₀) fun j hj ↦ r.2 ⟨j, hj⟩
    have hw'_eval := congr_fun hX ((mpsSplitConfig hM k w').1)
    rw [mpsSliceBlock_ofLp, ← hrest_eq,
      (mpsSplitConfig hM k).symm_apply_apply w', mpsGamma_apply, trace_fin_one',
      mul_fin_one'] at hw'_eval
    have hw'_prod : (wordProd A ((mpsSplitConfig hM k w').1)) 0 0 = (A j₀) 0 0 := by
      have hw'0 : w' (ringSite M k 0) = j₀ :=
        patchRange_apply_of_lt k (by omega) w (fun _ ↦ j₀) 0
      have harg : (mpsSplitConfig hM k w').1 = fun _ : Fin 1 ↦ j₀ := by
        funext t
        fin_cases t
        exact hw'0
      rw [harg, wordProd_succ, wordProd_zero, mul_one]
    rw [hw'_prod] at hw'_eval
    rw [← hw_eval, ← hw'_eval]
    field_simp [hj0]
  rw [Submodule.mem_span_singleton]
  refine ⟨ψ.ofLp w₀ / ((A j₀) 0 0) ^ M, ?_⟩
  ext w
  rw [PiLp.smul_apply, smul_eq_mul, mpsStateVec_ofLp, mpsState_apply, trace_fin_one']
  have hiter : ∀ (m : ℕ) (hm : m ≤ M) (w' : Fin M → Fin g),
      (∀ s : Fin M, m ≤ s.1 → w' s = j₀) →
      ψ.ofLp w' =
        ((wordProd A (fun t : Fin m ↦ w' ⟨t.1, by omega⟩)) 0 0 / ((A j₀) 0 0) ^ m) *
          ψ.ofLp w₀ := by
    intro m
    induction m with
    | zero =>
      intro _ w' hw'
      have hw'_eq : w' = w₀ := funext fun s ↦ hw' s (Nat.zero_le _)
      subst hw'_eq
      simp [wordProd_zero]
    | succ m ih =>
      intro hm w' hw'
      let k : ZMod M := (m : ZMod M)
      have hk_site : ringSite M k 0 = ⟨m, by omega⟩ := by
        ext
        simp [ringSite, k, Nat.mod_eq_of_lt (by omega : m < M)]
      let w'' : Fin M → Fin g := patchRange k 1 w' (fun _ ↦ j₀)
      have hw''_spec : ∀ s : Fin M, m ≤ s.1 → w'' s = j₀ := by
        intro s hs
        by_cases hsm : s.1 = m
        · have hs_eq : s = ringSite M k 0 := by ext; rw [hk_site]; exact hsm
          rw [hs_eq]
          exact patchRange_apply_of_lt k (by omega) w' (fun _ ↦ j₀) 0
        · dsimp only [w'']
          rw [patchRange_apply_of_not_mem k w' (fun _ ↦ j₀)]
          · exact hw' s (by omega)
          · intro j hj
            fin_cases j
            rw [hk_site] at hj
            exact hsm (congr_arg Fin.val hj).symm
      have hw''_lt : ∀ t : Fin m, w'' ⟨t.1, by omega⟩ = w' ⟨t.1, by omega⟩ := by
        intro t
        refine patchRange_apply_of_not_mem k w' (fun _ ↦ j₀) fun j hj ↦ ?_
        fin_cases j
        rw [hk_site] at hj
        have hval := congr_arg Fin.val hj
        dsimp at hval
        omega
      rw [hsite_ratio k w', hk_site, ih (by omega) w'' hw''_spec]
      have hsnoc : (fun t : Fin (m + 1) ↦ w' ⟨t.1, by omega⟩) =
          Fin.snoc (fun t : Fin m ↦ w'' ⟨t.1, by omega⟩) (w' ⟨m, by omega⟩) := by
        ext t
        cases t using Fin.lastCases with
        | last => simp
        | cast j => simp [hw''_lt j]
      have hm_mul : (wordProd A (fun t : Fin (m + 1) ↦ w' ⟨t.1, by omega⟩)) 0 0 =
          (wordProd A (fun t : Fin m ↦ w'' ⟨t.1, by omega⟩)) 0 0 * (A (w' ⟨m, by omega⟩)) 0 0 := by
        rw [hsnoc, wordProd_snoc, mul_fin_one']
      rw [hm_mul, pow_succ']
      field_simp [hj0]
  have hfull := hiter M le_rfl w (fun s hs ↦ absurd s.2 (not_lt.mpr hs))
  have hw_eq : (fun t : Fin M ↦ w ⟨t.1, t.2⟩) = w := rfl
  rw [hw_eq] at hfull
  rw [hfull]
  field_simp [hj0]

/-- Generic uniqueness of the ground state of the MPS parent Hamiltonian: for physical dimension
`2 ≤ g`, bond dimension `1 ≤ n`, block length `L = 2 * Nat.clog g n`, and periodic ring size
`M ≥ L + 1`, outside a Lebesgue-null set of `A : Fin g → Matrix (Fin n) (Fin n) ℂ`,
`mpsStateVec A ≠ 0` and the ground-state kernel of `mpsParentHamiltonian A hM` is the
1-dimensional space `Submodule.span ℂ {mpsStateVec A}`. -/
theorem generic_mps_unique_ground_state {g n M : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hM : 2 * Nat.clog g n + 1 ≤ M) :
    MeasureTheory.volume
      {A : Fin g → Matrix (Fin n) (Fin n) ℂ |
        ¬ (mpsStateVec (M := M) A ≠ 0 ∧
          LinearMap.ker (mpsParentHamiltonian A (L := 2 * Nat.clog g n) hM :
            EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ] EuclideanSpace ℂ (Fin M → Fin g)) =
            Submodule.span ℂ {mpsStateVec (M := M) A})} = 0 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hclog1 : Nat.clog g 1 = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by omega)).mpr (by simp))
    generalize hL_eq : 2 * Nat.clog g 1 = L0 at hM ⊢
    have hL0 : L0 = 0 := by rw [← hL_eq, hclog1, mul_zero]
    subst hL0
    have hsub : {A : Fin g → Matrix (Fin 1) (Fin 1) ℂ |
        ¬ (mpsStateVec (M := M) A ≠ 0 ∧
          LinearMap.ker (mpsParentHamiltonian A (L := 0) hM :
            EuclideanSpace ℂ (Fin M → Fin g) →ₗ[ℂ] EuclideanSpace ℂ (Fin M → Fin g)) =
            Submodule.span ℂ {mpsStateVec (M := M) A})} ⊆ {0} := by
      intro A hA
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hA ⊢
      by_contra hne
      exact hA (unique_ground_state_one_dim_of_ne_zero hM hne)
    exact MeasureTheory.measure_mono_null hsub (volume_singleton_zero_one_dim hg)
  · have hclog_pos : 1 ≤ 2 * Nat.clog g n := by
      have h1 : 1 ≤ Nat.clog g n := by
        by_contra h0
        have heq0 : Nat.clog g n = 0 := by omega
        have hle := (Nat.clog_le_iff_le_pow (by omega)).mp (le_of_eq heq0)
        rw [pow_zero] at hle
        omega
      omega
    refine MeasureTheory.measure_mono_null (fun A hA ↦ ?_)
      (generic_mpsGamma_injective (L := 2 * Nat.clog g n) hg hn le_rfl)
    simp only [Set.mem_ofPred_eq] at hA ⊢
    intro hinj
    exact hA ⟨(mpsStateVec_ne_zero_iff A).mpr
        (mpsState_ne_zero_of_injective hn hclog_pos (by omega) hinj),
      mps_unique_ground_state_of_injective hn hclog_pos hM hinj⟩

end ParentHamiltonian

section ConditionC1AndConjecture

/-- **Condition C1** (Perez-García et al. 2006): there exists `1 ≤ L` such that length-`L`
products of `A : Fin g → Matrix (Fin n) (Fin n) ℂ` span `Matrix (Fin n) (Fin n) ℂ`. -/
def IsConditionC1 {g n : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ wordSpan A L = ⊤

theorem isConditionC1_def {g n : ℕ} (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    IsConditionC1 A ↔ ∃ L : ℕ, 1 ≤ L ∧ wordSpan A L = ⊤ := Iff.rfl

theorem isConditionC1_iff_isWieGeneratingSystem {g n : ℕ} (hn : 2 ≤ n)
    (A : Fin g → Matrix (Fin n) (Fin n) ℂ) :
    IsConditionC1 A ↔ IsWieGeneratingSystem A := by
  constructor
  · rintro ⟨L, _, hL⟩
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩
    rcases Nat.eq_zero_or_pos L with rfl | hL1
    · exfalso
      have h1 := congrArg (fun S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ↦
        Module.finrank ℂ S) hL
      rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
      have h0 : Module.finrank ℂ (wordSpan A 0) ≤ 1 := by
        rw [wordSpan_zero]; exact (finrank_span_le_card _).trans (by simp)
      nlinarith
    · exact ⟨L, hL1, hL⟩

/-- Conjecture on the injectivity of `Γ_L`: there exists a function `L : ℕ → ℕ` with
`L(n) = Θ(n ^ 2)` such that for any `g, n : ℕ` and any `A : Fin g → Matrix (Fin n) (Fin n) ℂ`
satisfying Condition C1, `Γ_m` is injective for all `m ≥ L n`. -/
def InjectivityGammaLConjecture : Prop :=
  ∃ L : ℕ → ℕ,
    Asymptotics.IsTheta Filter.atTop (fun n ↦ (L n : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)) ∧
      ∀ (g n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
        IsConditionC1 A → ∀ m : ℕ, L n ≤ m → Function.Injective (mpsGamma (L := m) A)

theorem injectivityGammaLConjecture_def :
    InjectivityGammaLConjecture ↔
      ∃ L : ℕ → ℕ,
        Asymptotics.IsTheta Filter.atTop (fun n ↦ (L n : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)) ∧
          ∀ (g n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) ℂ),
            IsConditionC1 A → ∀ m : ℕ, L n ≤ m → Function.Injective (mpsGamma (L := m) A) :=
  Iff.rfl

end ConditionC1AndConjecture

end Papers.arxiv_2301_08241
