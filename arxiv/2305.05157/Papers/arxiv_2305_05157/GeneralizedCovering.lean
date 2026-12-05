module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.InformationSet

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalized Covering Radius of Linear Codes

This module formalizes the $t$-th generalized covering radius $R_t(C)$ of a linear code
$C \le (\iota \to F)$ (Section 2.1 of Langton and Raviv, `arXiv:2305.05157v1`), its equivalence
with the ordinary covering radius $R_1(C_t)$ of the scalar-extended code $C_t$ over a degree-$t$
field extension $E / F$, monotonicity up to $R_{n-k}(C) = n - k$, subadditivity
$R_{t_1 + t_2}(C) \le R_{t_1}(C) + R_{t_2}(C)$, and the specialization $R_t(C) = t$ ($1 \le t \le
n - k$) for codes of ordinary covering radius $1$ such as Hamming codes.

## Main declarations

* `Papers.«arxiv-2305.05157».generalizedCoveringRadius`: the $t$-th generalized covering radius
  $R_t(C)$ defined via joint support coverage of $t$-tuples of ambient words.
* `Papers.«arxiv-2305.05157».extensionCode`: the scalar-extended linear code
  $C_t = \mathrm{span}_E(C) \le (\iota \to E)$ over a field extension $E / F$.
* `Papers.«arxiv-2305.05157».generalizedCoveringRadius_eq_coveringRadius_extensionCode`: equivalence
  $R_t(C) = R_1(C_t)$ when $[E : F] = t$.
* `Papers.«arxiv-2305.05157».generalizedCoveringRadius_mono`,
  `Papers.«arxiv-2305.05157».generalizedCoveringRadius_le_card_sub_finrank`,
  `Papers.«arxiv-2305.05157».generalizedCoveringRadius_card_sub_finrank_eq`: monotonicity
  $R_1(C) \le \dots \le R_{n-k}(C) = n - k$.
* `Papers.«arxiv-2305.05157».generalizedCoveringRadius_add_le`: subadditivity
  $R_{t_1 + t_2}(C) \le R_{t_1}(C) + R_{t_2}(C)$.
* `Papers.«arxiv-2305.05157».generalizedCoveringRadius_eq_of_coveringRadius_eq_one`: exact formula
  $R_t(C) = t$ for $1 \le t \le n - k$ whenever $R_1(C) = 1$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 2.1):
  * `\label{def:gereralizedradius2}`: `generalizedCoveringRadius`,
    `generalizedCoveringRadius_le_iff`.
  * `\label{def:generalizedradius4}`: `extensionCode`, `generatedBy_map_eq_extensionCode`,
    `generalizedCoveringRadius_eq_coveringRadius_extensionCode`.
  * `\label{monotone}`: `generalizedCoveringRadius_mono`,
    `generalizedCoveringRadius_le_card_sub_finrank`,
    `generalizedCoveringRadius_card_sub_finrank_eq`.
  * `\label{subadditive}`: `generalizedCoveringRadius_add_le`.
-/

@[expose] public section

open Finset Function Matrix Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

/-! ### 1. Definition and Basic Properties of Generalized Covering Radius -/

section GeneralizedCoveringDef

variable {F ι : Type*} [Field F]

/-- The $t$-th generalized covering radius $R_t(C)$ of a linear code $C \le (\iota \to F)$: the
minimum integer $r$ such that every $t$-tuple $(v_0, \dots, v_{t-1})$ of words in $\iota \to F$ can
be covered by $t$ codewords $(c_0, \dots, c_{t-1})$ in $C$ whose difference supports have union of
cardinality at most $r$. -/
noncomputable def generalizedCoveringRadius (C : LinearCode F ι) (t : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ v : Fin t → ι → F, ∃ c : Fin t → C,
    (⋃ i : Fin t, Function.support (v i - (c i : ι → F))).ncard ≤ r}

/-- Defining equation for `generalizedCoveringRadius`. -/
theorem generalizedCoveringRadius_def (C : LinearCode F ι) (t : ℕ) :
    generalizedCoveringRadius C t =
      sInf {r : ℕ | ∀ v : Fin t → ι → F, ∃ c : Fin t → C,
        (⋃ i : Fin t, Function.support (v i - (c i : ι → F))).ncard ≤ r} :=
  rfl

private theorem generalizedCoveringRadius_set_nonempty [Finite ι] (C : LinearCode F ι) (t : ℕ) :
    {r : ℕ | ∀ v : Fin t → ι → F, ∃ c : Fin t → C,
      (⋃ i : Fin t, Function.support (v i - (c i : ι → F))).ncard ≤ r}.Nonempty := by
  let _ := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, fun v ↦ ⟨fun _ ↦ 0, ?_⟩⟩
  simpa using Set.ncard_le_ncard
    (Set.subset_univ (⋃ i : Fin t, Function.support (v i - (0 : ι → F)))) (Set.toFinite _)

/-- Over a finite coordinate set `ι`, `generalizedCoveringRadius C t` is attained by a covering
family for every `t`-tuple of words. -/
theorem generalizedCoveringRadius_spec [Finite ι] (C : LinearCode F ι) (t : ℕ) :
    ∀ v : Fin t → ι → F, ∃ c : Fin t → C,
      (⋃ i : Fin t, Function.support (v i - (c i : ι → F))).ncard ≤
        generalizedCoveringRadius C t :=
  Nat.sInf_mem (generalizedCoveringRadius_set_nonempty C t)

/-- Upper-bound characterization of `generalizedCoveringRadius C t`. -/
theorem generalizedCoveringRadius_le_iff [Finite ι] {C : LinearCode F ι} {t r : ℕ} :
    generalizedCoveringRadius C t ≤ r ↔
      ∀ v : Fin t → ι → F, ∃ c : Fin t → C,
        (⋃ i : Fin t, Function.support (v i - (c i : ι → F))).ncard ≤ r := by
  refine ⟨fun hle v ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨c, hc⟩ := generalizedCoveringRadius_spec C t v
  exact ⟨c, hc.trans hle⟩

/-- Every generalized covering radius is at most the coordinate length `Fintype.card ι`. -/
theorem generalizedCoveringRadius_le_card [Fintype ι] (C : LinearCode F ι) (t : ℕ) :
    generalizedCoveringRadius C t ≤ Fintype.card ι := by
  rw [generalizedCoveringRadius_le_iff]
  intro v
  refine ⟨fun _ ↦ 0, ?_⟩
  simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set ι))

/-- For `t = 0`, the generalized covering radius is `0`. -/
@[simp]
theorem generalizedCoveringRadius_zero (C : LinearCode F ι) :
    generalizedCoveringRadius C 0 = 0 := by
  rw [generalizedCoveringRadius_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le fun _ ↦ ⟨fun i ↦ i.elim0, by simp⟩)

/-- For `t = 1`, `generalizedCoveringRadius C 1` coincides with the ordinary covering radius
`TauCeti.coveringRadius (C : Set (ι → F))`. -/
theorem generalizedCoveringRadius_one_eq_coveringRadius [Fintype ι] [Fintype F] [DecidableEq F]
    (C : LinearCode F ι) :
    generalizedCoveringRadius C 1 = coveringRadius (C : Set (ι → F)) := by
  have hCne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  apply le_antisymm
  · rw [generalizedCoveringRadius_le_iff]
    intro v
    obtain ⟨c₀, hc₀C, hdist⟩ :=
      exists_mem_hammingDist_eq_hammingDistInf (v 0) hCne
    refine ⟨fun _ ↦ ⟨c₀, hc₀C⟩, ?_⟩
    have hunion : (⋃ i : Fin 1, Function.support (v i - c₀)) = Function.support (v 0 - c₀) := by
      ext j
      simp
    rw [hunion, ← hammingNorm_eq_ncard_support, ← hammingDist_eq_hammingNorm_sub, hdist]
    exact hammingDistInf_le_coveringRadius hCne (v 0)
  · rw [coveringRadius_le_iff hCne]
    intro y
    obtain ⟨c, hc⟩ := generalizedCoveringRadius_spec C 1 (fun _ ↦ y)
    have hunion :
        (⋃ i : Fin 1, Function.support (y - (c i : ι → F))) =
          Function.support (y - (c 0 : ι → F)) := by
      ext j
      simp
    rw [hunion, ← hammingNorm_eq_ncard_support, ← hammingDist_eq_hammingNorm_sub] at hc
    exact ⟨(c 0 : ι → F), (c 0).2, mem_hammingBall.mpr (hammingDist_comm y _ ▸ hc)⟩

end GeneralizedCoveringDef

/-! ### 2. Equivalence via Scalar Extension $C_t$ -/

section ExtensionCode

variable {F ι : Type*} [Field F]

/-- The scalar-extended linear code $C_E = \mathrm{span}_E(C) \le (\iota \to E)$ obtained by
embedding codewords of $C \le (\iota \to F)$ into $\iota \to E$ along `algebraMap F E`. -/
noncomputable def extensionCode (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    LinearCode E ι :=
  Submodule.span E ((fun (c : ι → F) (i : ι) ↦ algebraMap F E (c i)) '' (C : Set (ι → F)))

/-- Defining formula for `extensionCode`. -/
theorem extensionCode_def (E : Type*) [Field E] [Algebra F E] (C : LinearCode F ι) :
    extensionCode E C =
      Submodule.span E ((fun (c : ι → F) (i : ι) ↦ algebraMap F E (c i)) '' (C : Set (ι → F))) :=
  rfl

/-- Mapping a generator matrix `G` of `C` along `algebraMap F E` yields a generator matrix of
`extensionCode E C`. -/
theorem generatedBy_map_eq_extensionCode {ρ : Type*} [Fintype ρ] (E : Type*) [Field E] [Algebra F E]
    (G : Matrix ρ ι F) :
    (G.map (algebraMap F E)).generatedBy = extensionCode E G.generatedBy := by
  apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]
    intro r
    exact Submodule.subset_span ⟨G.row r, G.row_mem_generatedBy r, rfl⟩
  · rw [extensionCode_def, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    rw [SetLike.mem_coe, Matrix.mem_generatedBy_iff]
    refine ⟨fun r ↦ algebraMap F E (a r), ?_⟩
    ext i
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]

/-- Characterization of `generalizedCoveringRadius C t` as the ordinary covering radius
$R_1(C_t)$ of the scalar-extended code `extensionCode E C` over any degree-$t$ field extension
`E / F` (`1 ≤ t`). -/
theorem generalizedCoveringRadius_eq_coveringRadius_extensionCode [Fintype ι]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (C : LinearCode F ι) {t : ℕ} (ht : Module.finrank F E = t) :
    generalizedCoveringRadius C t = coveringRadius (extensionCode E C : Set (ι → E)) := by
  classical
  let b : Module.Basis (Fin t) F E := Module.finBasisOfFinrankEq F E ht
  have hCne : (extensionCode E C : Set (ι → E)).Nonempty := ⟨0, (extensionCode E C).zero_mem⟩
  let embed : (ι → F) → (ι → E) := fun x j ↦ algebraMap F E (x j)
  have hembed_mem : ∀ {c : ι → F}, c ∈ C → embed c ∈ extensionCode E C := fun {c} hc ↦
    Submodule.subset_span ⟨c, hc, rfl⟩
  have hcoord_mem : ∀ {u : ι → E}, u ∈ extensionCode E C →
      ∀ i : Fin t, (fun j : ι ↦ b.repr (u j) i) ∈ C := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      intro i
      rcases hx with ⟨c', hc, rfl⟩
      have hvec : (fun j : ι ↦ b.repr (embed c' j) i) = b.repr 1 i • c' := by
        ext j
        have hsmul : embed c' j = c' j • (1 : E) := by
          simp [embed, Algebra.smul_def]
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, Pi.smul_apply, smul_eq_mul]
      rw [hvec]
      exact C.smul_mem _ hc
    | zero =>
      intro i
      convert C.zero_mem using 1
      ext j
      simp
    | add x y _ _ hx hy =>
      intro i
      convert C.add_mem (hx i) (hy i) using 1
      ext j
      simp
    | smul a x _ hx =>
      intro i
      have hvec : (fun j : ι ↦ b.repr ((a • x) j) i) =
          ∑ k : Fin t, b.repr (a * b k) i • (fun j : ι ↦ b.repr (x j) k) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm a (x j)]
        conv_lhs => rw [← b.sum_repr (x j)]
        rw [Finset.sum_mul, map_sum]
        induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]
          congr 1
          rw [smul_mul_assoc, mul_comm (b k) a, map_smul, Finsupp.smul_apply, smul_eq_mul,
            mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun k _ ↦ C.smul_mem _ (hx k)
  have hsupp_eq : ∀ (v c : Fin t → ι → F),
      Function.support
          ((fun j : ι ↦ ∑ i : Fin t, v i j • b i) - (fun j : ι ↦ ∑ i : Fin t, c i j • b i)) =
        ⋃ i : Fin t, Function.support (v i - c i) := by
    intro v c
    ext j
    simp only [Function.mem_support, Pi.sub_apply, Set.mem_iUnion, ne_eq]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    · rintro ⟨i, hi⟩ heq
      have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun k ↦ v k j - c k j) heq i
      exact hi h0
  apply le_antisymm
  · rw [generalizedCoveringRadius_le_iff]
    intro v
    let u : ι → E := fun j ↦ ∑ i : Fin t, v i j • b i
    obtain ⟨w, hwC, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf u hCne
    let c : Fin t → C := fun i ↦ ⟨fun j ↦ b.repr (w j) i, hcoord_mem hwC i⟩
    have hw_eq : w = fun j : ι ↦ ∑ i : Fin t, (c i : ι → F) j • b i := by
      ext j
      simp [c]
    refine ⟨c, ?_⟩
    rw [← hsupp_eq v (fun i ↦ (c i : ι → F)), ← hw_eq, ← hammingNorm_eq_ncard_support,
      ← hammingDist_eq_hammingNorm_sub, hdist]
    exact hammingDistInf_le_coveringRadius hCne u
  · rw [coveringRadius_le_iff hCne]
    intro u
    let v : Fin t → ι → F := fun i j ↦ b.repr (u j) i
    obtain ⟨c, hc⟩ := generalizedCoveringRadius_spec C t v
    let w : ι → E := fun j ↦ ∑ i : Fin t, (c i : ι → F) j • b i
    have hwC : w ∈ extensionCode E C := by
      have hw_sum : w = ∑ i : Fin t, b i • embed (c i : ι → F) := by
        ext j
        simp only [w, embed, Finset.sum_apply, Algebra.smul_def, mul_comm]
        rfl
      rw [hw_sum]
      exact Submodule.sum_mem _ fun i _ ↦ (extensionCode E C).smul_mem _ (hembed_mem (c i).2)
    have hu_eq : u = fun j : ι ↦ ∑ i : Fin t, v i j • b i := by
      ext j
      simp [v]
    refine ⟨w, hwC, mem_hammingBall.mpr ?_⟩
    rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub, hammingNorm_eq_ncard_support, hu_eq,
      hsupp_eq v (fun i ↦ (c i : ι → F))]
    exact hc

end ExtensionCode

/-! ### 3. Monotonicity, Redundancy Attainment, and Subadditivity -/

section MonotoneAndSubadditive

variable {F ι : Type*} [Field F]

/-- **Monotonicity of generalized covering radius**: $R_{t_1}(C) \le R_{t_2}(C)$ whenever
$t_1 \le t_2$. -/
theorem generalizedCoveringRadius_mono [Finite ι] (C : LinearCode F ι) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) :
    generalizedCoveringRadius C t₁ ≤ generalizedCoveringRadius C t₂ := by
  rw [generalizedCoveringRadius_le_iff]
  intro v
  let f : Fin t₁ ↪ Fin t₂ := Fin.castLEEmb ht
  let v' : Fin t₂ → ι → F := fun j ↦ if hj : j.1 < t₁ then v ⟨j.1, hj⟩ else 0
  obtain ⟨c', hc'⟩ := generalizedCoveringRadius_spec C t₂ v'
  refine ⟨fun i ↦ c' (f i), (Set.ncard_le_ncard ?_).trans hc'⟩
  intro m hm
  rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
  refine Set.mem_iUnion.mpr ⟨f i, ?_⟩
  have hv' : v' (f i) = v i := by
    simp [v', f, i.2]
  rwa [hv']

/-- **Redundancy upper bound**: $R_t(C) \le n - k$ for every $t \in \mathbb{N}$ and every
$[n, k]$ linear code $C$. -/
theorem generalizedCoveringRadius_le_card_sub_finrank [Fintype ι] (C : LinearCode F ι) (t : ℕ) :
    generalizedCoveringRadius C t ≤ Fintype.card ι - Module.finrank F C := by
  obtain ⟨s, _, hsInfo⟩ := exists_isInformationSet C
  have hs_card : s.ncard = Module.finrank F C := hsInfo.ncard_eq_finrank
  rw [generalizedCoveringRadius_le_iff]
  intro v
  refine ⟨fun i ↦ hsInfo.equiv.symm fun j : s ↦ v i j, ?_⟩
  have hsub :
      (⋃ i : Fin t, Function.support (v i - (hsInfo.equiv.symm fun j : s ↦ v i j : ι → F))) ⊆
        sᶜ := by
    intro m hm hms
    rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
    rw [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hi
    exact hi (hsInfo.equiv_symm_apply (fun j : s ↦ v i j) ⟨m, hms⟩).symm
  have hcompl : sᶜ.ncard = Fintype.card ι - Module.finrank F C := by
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs_card] at hsum
    omega
  exact (Set.ncard_le_ncard hsub).trans hcompl.le

/-- **Redundancy attainment**: $R_{n-k}(C) = n - k$ for every $[n, k]$ linear code $C$. -/
theorem generalizedCoveringRadius_card_sub_finrank_eq [Fintype ι] (C : LinearCode F ι) :
    generalizedCoveringRadius C (Fintype.card ι - Module.finrank F C) =
      Fintype.card ι - Module.finrank F C := by
  classical
  set r := Fintype.card ι - Module.finrank F C
  apply le_antisymm (generalizedCoveringRadius_le_card_sub_finrank C r)
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · omega
  obtain ⟨H, hH, hHli⟩ := LinearCode.exists_isParityCheckMatrix C
  have hH_surj : Function.Surjective H.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrk : Module.finrank F (LinearMap.range H.mulVecLin) = r := by
      change H.rank = r
      rw [H.rank_eq_finrank_span_row, finrank_span_eq_card hHli, Fintype.card_fin]
    rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : Fin r → (Fin r → F) := fun i ↦ Pi.single i 1
  have hv_exists : ∀ i : Fin r, ∃ v : ι → F, H *ᵥ v = e i := fun i ↦ hH_surj (e i)
  let v : Fin r → ι → F := fun i ↦ (hv_exists i).choose
  have hv_spec : ∀ i : Fin r, H *ᵥ v i = e i := fun i ↦ (hv_exists i).choose_spec
  obtain ⟨c, hc⟩ := generalizedCoveringRadius_spec C r v
  set I : Set ι := ⋃ i : Fin r, Function.support (v i - (c i : ι → F))
  by_contra hlt
  push Not at hlt
  have hI_lt : I.ncard < r := lt_of_le_of_lt hc hlt
  let V_I : Submodule F (Fin r → F) :=
    Submodule.span F ((fun j : ι ↦ H.col j) '' I)
  have hdim_lt : Module.finrank F V_I < r := by
    calc
      Module.finrank F V_I ≤ ((fun j : ι ↦ H.col j) '' I).ncard :=
        finrank_span_le_ncard _ (Set.toFinite _)
      _ ≤ I.ncard := Set.ncard_image_le
      _ < r := hI_lt
  have htop_dim : Module.finrank F (Fin r → F) = r := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hne_top : V_I ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, htop_dim] at hdim_lt
    omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V_I
  have hW_nontriv : Nontrivial W := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hWbot
    have hVtop : V_I = ⊤ := by
      rw [← top_le_iff, ← hW.sup_eq_top, hWbot, sup_bot_eq]
    exact hne_top hVtop
  have hW_pos : 0 < Module.finrank F W := Module.finrank_pos_iff.mpr hW_nontriv
  let bW := Module.finBasis F W
  let k₀ : Fin (Module.finrank F W) := ⟨0, hW_pos⟩
  let φ : (Fin r → F) →ₗ[F] F := (bW.coord k₀).comp (Submodule.projectionOnto W V_I hW.symm)
  have hφ_col : ∀ j ∈ I, φ (H.col j) = 0 := fun j hj ↦ by
    have hmem : H.col j ∈ V_I := Submodule.subset_span ⟨j, hj, rfl⟩
    have hp : (Submodule.projectionOnto W V_I hW.symm) (H.col j) = 0 :=
      Submodule.projectionOnto_apply_right hW.symm ⟨H.col j, hmem⟩
    simp [φ, hp]
  have hφ_e : ∀ i : Fin r, φ (e i) = 0 := by
    intro i
    have hci_ker : H *ᵥ (c i : ι → F) = 0 := by
      rw [LinearCode.isParityCheckMatrix_def] at hH
      have hchk : (c i : ι → F) ∈ H.checkedBy := by
        rw [hH]
        exact (c i).2
      exact Matrix.mem_checkedBy_iff.mp hchk
    have hdiff_mul : H *ᵥ (v i - (c i : ι → F)) = e i := by
      rw [Matrix.mulVec_sub, hv_spec i, hci_ker, sub_zero]
    have hcomb : e i = ∑ j : ι, (v i j - (c i : ι → F) j) • H.col j := by
      rw [← hdiff_mul]
      ext m
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hcomb, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hzero : v i j - (c i : ι → F) j = 0
    · simp [hzero]
    · have hjI : j ∈ I := Set.mem_iUnion.mpr ⟨i, by simpa [Function.mem_support] using hzero⟩
      rw [map_smul, hφ_col j hjI, smul_zero]
  have hφ_zero : φ = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    have hy : y = ∑ i : Fin r, y i • e i := by
      ext m
      simp [e, Pi.single_apply]
    rw [hy, map_sum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hφ_e i, smul_zero]
  have h1 : φ (bW k₀ : Fin r → F) = 1 := by
    have hp : (Submodule.projectionOnto W V_I hW.symm) (bW k₀ : Fin r → F) = bW k₀ :=
      Submodule.projectionOnto_apply_left hW.symm (bW k₀)
    simp [φ, hp]
  rw [hφ_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- **Chain of inequalities (Theorem 1)**: $R_1(C) \le R_t(C) \le R_{n-k}(C) = n - k$ for every
$1 \le t \le n - k$. -/
theorem generalizedCoveringRadius_chain [Fintype ι] (C : LinearCode F ι) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι - Module.finrank F C) :
    generalizedCoveringRadius C 1 ≤ generalizedCoveringRadius C t ∧
      generalizedCoveringRadius C t ≤
        generalizedCoveringRadius C (Fintype.card ι - Module.finrank F C) ∧
      generalizedCoveringRadius C (Fintype.card ι - Module.finrank F C) =
        Fintype.card ι - Module.finrank F C :=
  ⟨generalizedCoveringRadius_mono C ht1,
    generalizedCoveringRadius_mono C ht,
    generalizedCoveringRadius_card_sub_finrank_eq C⟩

/-- **Subadditivity (Theorem 2)**: $R_{t_1 + t_2}(C) \le R_{t_1}(C) + R_{t_2}(C)$ for all
$t_1, t_2 \in \mathbb{N}$. -/
theorem generalizedCoveringRadius_add_le [Finite ι] (C : LinearCode F ι) (t₁ t₂ : ℕ) :
    generalizedCoveringRadius C (t₁ + t₂) ≤
      generalizedCoveringRadius C t₁ + generalizedCoveringRadius C t₂ := by
  rw [generalizedCoveringRadius_le_iff]
  intro v
  let v₁ : Fin t₁ → ι → F := fun i ↦ v (Fin.castAdd t₂ i)
  let v₂ : Fin t₂ → ι → F := fun j ↦ v (Fin.natAdd t₁ j)
  obtain ⟨c₁, hc₁⟩ := generalizedCoveringRadius_spec C t₁ v₁
  obtain ⟨c₂, hc₂⟩ := generalizedCoveringRadius_spec C t₂ v₂
  let c : Fin (t₁ + t₂) → C := Fin.addCases c₁ c₂
  refine ⟨c, ?_⟩
  have hunion :
      (⋃ k : Fin (t₁ + t₂), Function.support (v k - (c k : ι → F))) =
        (⋃ i : Fin t₁, Function.support (v₁ i - (c₁ i : ι → F))) ∪
          (⋃ j : Fin t₂, Function.support (v₂ j - (c₂ j : ι → F))) := by
    ext m
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      refine Fin.addCases
        (motive := fun k ↦ v k m - (c k : ι → F) m ≠ 0 →
          (∃ i : Fin t₁, v₁ i m - (c₁ i : ι → F) m ≠ 0) ∨
            ∃ j : Fin t₂, v₂ j m - (c₂ j : ι → F) m ≠ 0)
        (fun i hi ↦ Or.inl ⟨i, by simpa [v₁, c] using hi⟩)
        (fun j hj ↦ Or.inr ⟨j, by simpa [v₂, c] using hj⟩) k hk
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd t₂ i, by simpa [v₁, c] using hi⟩
      · exact ⟨Fin.natAdd t₁ j, by simpa [v₂, c] using hj⟩
  rw [hunion]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hc₁ hc₂)

/-- **Application to codes of covering radius 1 (e.g., Hamming codes)**: if $R_1(C) = 1$, then
$R_t(C) = t$ for every $1 \le t \le n - k$. -/
theorem generalizedCoveringRadius_eq_of_coveringRadius_eq_one [Fintype ι] [Fintype F]
    [DecidableEq F] {C : LinearCode F ι} (hR1 : coveringRadius (C : Set (ι → F)) = 1)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ Fintype.card ι - Module.finrank F C) :
    generalizedCoveringRadius C t = t := by
  have hub : ∀ m : ℕ, generalizedCoveringRadius C m ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        generalizedCoveringRadius C (m + 1) ≤
            generalizedCoveringRadius C m + generalizedCoveringRadius C 1 :=
          generalizedCoveringRadius_add_le C m 1
        _ ≤ m + 1 := by
          rw [generalizedCoveringRadius_one_eq_coveringRadius, hR1]
          omega
  set r := Fintype.card ι - Module.finrank F C
  have hdown : ∀ d : ℕ, d ≤ r - t → r - d ≤ generalizedCoveringRadius C (r - d) := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      exact (generalizedCoveringRadius_card_sub_finrank_eq C).ge
    | succ d ih =>
      have hprev := ih (by omega)
      have hstep := generalizedCoveringRadius_add_le C (r - (d + 1)) 1
      have h1 : generalizedCoveringRadius C 1 = 1 := by
        rw [generalizedCoveringRadius_one_eq_coveringRadius, hR1]
      have hsucc : r - (d + 1) + 1 = r - d := by omega
      rw [hsucc, h1] at hstep
      omega
  have h1 := hub t
  have h2 := hdown (r - t) le_rfl
  have heq : r - (r - t) = t := by omega
  rw [heq] at h2
  omega

end MonotoneAndSubadditive

end Papers.arxiv_2305_05157
