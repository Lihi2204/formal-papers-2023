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

public import Papers.arxiv_2305_05157.ReedMullerGHW

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Graded-Lexicographic Monomial Footprint Bound for $q$-ary Reed–Muller Codes

This module establishes the graded-lexicographic monomial footprint lower bound (Heijnen–Pellikaan)
used in the proof of **Theorem 11** (`\label{theorem:RMqChainedMatrix}`, Langton & Raviv,
`arXiv:2305.05157v1`, Section 4.1):

* `upShadow`, `upShadow_mono`, `upShadow_succ_decompose`: Upper shadow
  $\mathrm{UpShadow}(A) = \{u \in \{0,\ldots,q-1\}^m \mid \exists a \in A,\; a \le u\}$ and its
  coordinate-slice decomposition.
* `upShadow_card_le_ncard_subcodeSupport`: Every $t$-dimensional subcode
  $D \le \mathrm{RM}_q(r, m)$ admits a $t$-element set
  $A \subseteq \mathrm{reducedExponentsLE}\, q\, r\, m$ of reduced exponents such that
  $|\mathrm{UpShadow}(A)| \le |\mathrm{supp}(D)|$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1,
  `\label{theorem:RMqChainedMatrix}`): `upShadow`, `upShadow_card_le_ncard_subcodeSupport`.
-/

public section

open Finset Function Matrix MvPolynomial Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section MonomialFootprint

/-- Upper shadow
$\mathrm{UpShadow}(A) = \{u \in \{0,\ldots,q-1\}^m \mid \exists a \in A,\; a \le u\}$
of $A \subseteq \{0,\ldots,q-1\}^m$. -/
def upShadow (q m : ℕ) (A : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  (reducedExponents q m).filter fun u ↦ ∃ a ∈ A, ∀ i, a i ≤ u i

@[simp]
theorem mem_upShadow_iff {q m : ℕ} {A : Finset (Fin m → ℕ)} {u : Fin m → ℕ} :
    u ∈ upShadow q m A ↔ u ∈ reducedExponents q m ∧ ∃ a ∈ A, ∀ i, a i ≤ u i := by
  simp [upShadow]

/-- Monotonicity of `upShadow` with respect to set inclusion. -/
theorem upShadow_mono {q m : ℕ} {A B : Finset (Fin m → ℕ)} (hAB : A ⊆ B) :
    upShadow q m A ⊆ upShadow q m B := by
  intro u hu
  simp only [upShadow, Finset.mem_filter] at hu ⊢
  rcases hu with ⟨hu_red, a, ha, hle⟩
  exact ⟨hu_red, a, hAB ha, hle⟩

/-- Slice decomposition of `#(upShadow q (m + 1) A)` along the last coordinate $u_m = c < q$. -/
theorem upShadow_succ_decompose (q m : ℕ) {A : Finset (Fin (m + 1) → ℕ)}
    (hA : A ⊆ reducedExponents q (m + 1)) :
    #(upShadow q (m + 1) A) =
      ∑ c ∈ Finset.range q,
        #(upShadow q m ((reducedExponents q m).filter fun a' ↦
          ∃ d ≤ c, Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d ∈ A)) := by
  classical
  let slice : ℕ → Finset (Fin (m + 1) → ℕ) := fun c ↦
    (upShadow q m ((reducedExponents q m).filter fun a' ↦
      ∃ d ≤ c, Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d ∈ A)).image
        (fun u' ↦ Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) u' c)
  have hsnoc_inj : ∀ c : ℕ, Function.Injective
      (fun u' : Fin m → ℕ ↦ Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) u' c) := by
    intro c u₁ u₂ heq
    ext j
    simpa using congrFun heq j.castSucc
  have hdisj : (Finset.range q : Set ℕ).PairwiseDisjoint slice := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨u₁', _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨u₂', _, heq⟩
    have hlast := congrFun heq (Fin.last m)
    simp at hlast
    exact hne hlast.symm
  have hunion : upShadow q (m + 1) A = (Finset.range q).biUnion slice := by
    ext u
    simp only [upShadow, slice, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_reducedExponents_iff]
    constructor
    · rintro ⟨hu_red, a, ha, hle⟩
      refine ⟨u (Fin.last m), hu_red (Fin.last m), fun j ↦ u j.castSucc,
        ⟨fun j ↦ hu_red j.castSucc, fun j ↦ a j.castSucc, ⟨?_, a (Fin.last m),
          hle (Fin.last m), ?_⟩, fun j ↦ hle j.castSucc⟩, ?_⟩
      · intro j
        exact (mem_reducedExponents_iff.mp (hA ha)) j.castSucc
      · convert ha using 1
        ext k
        refine Fin.lastCases (by simp) (fun j ↦ by simp) k
      · ext k
        refine Fin.lastCases (by simp) (fun j ↦ by simp) k
    · rintro ⟨c, hc_lt, u', ⟨hu'_red, a', ⟨_, d, hdc, ha_mem⟩, ha'_le⟩, rfl⟩
      refine ⟨fun k ↦ Fin.lastCases (by simpa using hc_lt) (fun j ↦ by simpa using hu'_red j) k,
        Fin.snoc a' d, ha_mem, fun k ↦ ?_⟩
      refine Fin.lastCases (by simpa using hdc) (fun j ↦ by simpa using ha'_le j) k
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Finset.card_image_of_injective _ (hsnoc_inj c)

private noncomputable def polyCoeff (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (g : (Fin m → F) → F) (a : Fin m → ℕ) : F :=
  if ha : a ∈ reducedExponents (Fintype.card F) m then
    (monomialFunBasis F m).repr g ⟨a, ha⟩
  else 0

private lemma polyCoeff_apply_of_mem {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (g : (Fin m → F) → F) {a : Fin m → ℕ} (ha : a ∈ reducedExponents (Fintype.card F) m) :
    polyCoeff F m g a = (monomialFunBasis F m).repr g ⟨a, ha⟩ := by
  simp [polyCoeff, ha]

private lemma eq_sum_polyCoeff_monomialFun {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (g : (Fin m → F) → F) :
    g = ∑ a ∈ reducedExponents (Fintype.card F) m, polyCoeff F m g a • monomialFun F a := by
  have hsum := ((monomialFunBasis F m).sum_repr g).symm
  conv_lhs => rw [hsum]
  rw [Finset.sum_subtype (reducedExponents (Fintype.card F) m) (fun _ ↦ Iff.rfl)
    (f := fun a ↦ polyCoeff F m g a • monomialFun F a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyCoeff_apply_of_mem g i.2, monomialFunBasis_apply]

private lemma polyCoeff_ne_zero_mem_reducedExponentsLE {F : Type*} [Field F] [Fintype F]
    {r m : ℕ} {g : (Fin m → F) → F} (hg : g ∈ reedMullerCode F (r : ℤ) m)
    {a : Fin m → ℕ} (hcoeff : polyCoeff F m g a ≠ 0) :
    a ∈ reducedExponentsLE (Fintype.card F) (r : ℤ) m := by
  rw [reedMullerCode_def] at hg
  induction hg using Submodule.span_induction with
  | mem h hh =>
    rcases hh with ⟨b, hb, rfl⟩
    have hb_red : b ∈ reducedExponents (Fintype.card F) m :=
      mem_reducedExponents_iff.mpr (mem_reducedExponentsLE_iff.mp hb).1
    dsimp only [polyCoeff] at hcoeff
    split_ifs at hcoeff with ha
    · have hmon : monomialFun F b = monomialFunBasis F m ⟨b, hb_red⟩ :=
        (monomialFunBasis_apply F m ⟨b, hb_red⟩).symm
      rw [hmon, Module.Basis.repr_self, Finsupp.single_apply] at hcoeff
      by_cases heq : (⟨b, hb_red⟩ : {i // i ∈ reducedExponents (Fintype.card F) m}) = ⟨a, ha⟩
      · have hab : b = a := congrArg Subtype.val heq
        exact hab ▸ hb
      · simp [heq] at hcoeff
    · exact absurd rfl hcoeff
  | zero => simp [polyCoeff] at hcoeff
  | add x y _ _ ihx ihy =>
    by_contra hnot
    have hx0 : polyCoeff F m x a = 0 := by by_contra hx; exact hnot (ihx hx)
    have hy0 : polyCoeff F m y a = 0 := by by_contra hy; exact hnot (ihy hy)
    apply hcoeff
    by_cases ha : a ∈ reducedExponents (Fintype.card F) m
    · rw [polyCoeff_apply_of_mem _ ha] at hx0 hy0 ⊢
      rw [map_add, Finsupp.add_apply, hx0, hy0, add_zero]
    · simp [polyCoeff, ha]
  | smul c x _ ihx =>
    by_contra hnot
    have hx0 : polyCoeff F m x a = 0 := by by_contra hx; exact hnot (ihx hx)
    apply hcoeff
    by_cases ha : a ∈ reducedExponents (Fintype.card F) m
    · rw [polyCoeff_apply_of_mem _ ha] at hx0 ⊢
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hx0, mul_zero]
    · simp [polyCoeff, ha]

private lemma exists_polyCoeff_ne_zero_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {m : ℕ} {g : (Fin m → F) → F} (hg : g ≠ 0) :
    ∃ a ∈ reducedExponents (Fintype.card F) m, polyCoeff F m g a ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hg
  apply (monomialFunBasis F m).repr.injective
  ext ⟨a, ha⟩
  simp only [map_zero, Finsupp.zero_apply]
  have h := hall a ha
  rwa [polyCoeff_apply_of_mem g ha] at h

private noncomputable def leadingExp (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (g : (Fin m → F) → F) : Fin m → ℕ :=
  @dite _ (g ≠ 0) (Classical.propDecidable _)
    (fun hg ↦
      Classical.choose (Finset.exists_max_image
        (@Finset.filter _ (fun a ↦ polyCoeff F m g a ≠ 0) (Classical.decPred _)
          (reducedExponents (Fintype.card F) m))
        (radixVal (Fintype.card F) m)
        (by
          classical
          rcases exists_polyCoeff_ne_zero_of_ne_zero hg with ⟨a, ha, hc⟩
          exact ⟨a, by
            rw [@Finset.mem_filter _ (fun a ↦ polyCoeff F m g a ≠ 0) (Classical.decPred _)]
            exact ⟨ha, hc⟩⟩)))
    (fun _ ↦ 0)

private lemma leadingExp_spec {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {g : (Fin m → F) → F} (hg : g ≠ 0) :
    (leadingExp F m g ∈ reducedExponents (Fintype.card F) m ∧
      polyCoeff F m g (leadingExp F m g) ≠ 0) ∧
    ∀ a ∈ reducedExponents (Fintype.card F) m, polyCoeff F m g a ≠ 0 →
      radixVal (Fintype.card F) m a ≤ radixVal (Fintype.card F) m (leadingExp F m g) := by
  classical
  have hex : ((reducedExponents (Fintype.card F) m).filter fun a ↦
      polyCoeff F m g a ≠ 0).Nonempty := by
    rcases exists_polyCoeff_ne_zero_of_ne_zero hg with ⟨a, ha, hc⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hc⟩⟩
  have h := Classical.choose_spec (Finset.exists_max_image _ (radixVal (Fintype.card F) m) hex)
  have hdef : leadingExp F m g =
      Classical.choose (Finset.exists_max_image _ (radixVal (Fintype.card F) m) hex) := by
    simp [leadingExp, hg]
  rw [hdef]
  refine ⟨Finset.mem_filter.mp h.1, fun a ha hc ↦ h.2 a (Finset.mem_filter.mpr ⟨ha, hc⟩)⟩

private noncomputable def leadingExpSet (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (D : Submodule F ((Fin m → F) → F)) : Finset (Fin m → ℕ) :=
  @Finset.filter _ (fun a ↦ ∃ f ∈ D, f ≠ 0 ∧ leadingExp F m f = a) (Classical.decPred _)
    (reducedExponents (Fintype.card F) m)

private lemma mem_leadingExpSet_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {D : Submodule F ((Fin m → F) → F)} {a : Fin m → ℕ} :
    a ∈ leadingExpSet F m D ↔
      a ∈ reducedExponents (Fintype.card F) m ∧
        ∃ f ∈ D, f ≠ 0 ∧ leadingExp F m f = a := by
  rw [leadingExpSet, @Finset.mem_filter _ _ (Classical.decPred _)]

private lemma finrank_le_card_leadingExpSet {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (D : Submodule F ((Fin m → F) → F)) :
    Module.finrank F D ≤ #(leadingExpSet F m D) := by
  by_contra hlt
  have hlt' : #(leadingExpSet F m D) < Module.finrank F D := Nat.not_le.mp hlt
  let φ : D →ₗ[F] (leadingExpSet F m D → F) :=
    { toFun := fun f a ↦ polyCoeff F m f.1 a.1
      map_add' := fun f g ↦ by
        ext ⟨a, ha⟩
        have ha_red := (mem_leadingExpSet_iff.mp ha).1
        simp only [Submodule.coe_add, Pi.add_apply, polyCoeff_apply_of_mem _ ha_red, map_add,
          Finsupp.add_apply]
      map_smul' := fun c f ↦ by
        ext ⟨a, ha⟩
        have ha_red := (mem_leadingExpSet_iff.mp ha).1
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply,
          polyCoeff_apply_of_mem _ ha_red, map_smul, Finsupp.smul_apply] }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hle_cod : Module.finrank F (LinearMap.range φ) ≤ #(leadingExpSet F m D) := by
    have h1 := Submodule.finrank_le (LinearMap.range φ)
    simpa [Module.finrank_fintype_fun_eq_card] using h1
  have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by omega
  have hker_nt : Nontrivial (LinearMap.ker φ) := Module.finrank_pos_iff.mp hker_pos
  rcases exists_ne (0 : LinearMap.ker φ) with ⟨f, hf_ne⟩
  have hf1_ne : f.1.1 ≠ 0 := fun h0 ↦ hf_ne (Subtype.ext (Subtype.ext h0))
  have hspec := (leadingExp_spec hf1_ne).1
  have hmem : leadingExp F m f.1.1 ∈ leadingExpSet F m D :=
    mem_leadingExpSet_iff.mpr ⟨hspec.1, f.1.1, f.1.2, hf1_ne, rfl⟩
  have h0 : polyCoeff F m f.1.1 (leadingExp F m f.1.1) = 0 :=
    congrFun (LinearMap.mem_ker.mp f.2) ⟨leadingExp F m f.1.1, hmem⟩
  exact hspec.2 h0

private noncomputable def lastVarCoeff (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (f : (Fin (m + 1) → F) → F) (d : ℕ) (x' : Fin m → F) : F :=
  ∑ b' ∈ reducedExponents (Fintype.card F) m,
    polyCoeff F (m + 1) f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) b' d) •
      monomialFun F b' x'

private lemma polyCoeff_lastVarCoeff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : (Fin (m + 1) → F) → F) (d : ℕ)
    {a' : Fin m → ℕ} (ha' : a' ∈ reducedExponents (Fintype.card F) m) :
    polyCoeff F m (lastVarCoeff F f d) a' =
      polyCoeff F (m + 1) f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d) := by
  rw [polyCoeff_apply_of_mem _ ha']
  have hfun : lastVarCoeff F f d =
      ∑ b' ∈ reducedExponents (Fintype.card F) m,
        polyCoeff F (m + 1) f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) b' d) •
          monomialFun F b' := by
    ext x'
    simp [lastVarCoeff]
  have hfinsupp_sum : ∀ (s : Finset (Fin m → ℕ))
      (φ : (Fin m → ℕ) → {i // i ∈ reducedExponents (Fintype.card F) m} →₀ F)
      (x : {i // i ∈ reducedExponents (Fintype.card F) m}),
      (∑ b' ∈ s, φ b') x = ∑ b' ∈ s, φ b' x := by
    intro s φ x
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb _ => simp [Finset.sum_insert hb]
  rw [hfun, map_sum, hfinsupp_sum]
  have hterm : ∀ b' ∈ reducedExponents (Fintype.card F) m,
      ((monomialFunBasis F m).repr
        (polyCoeff F (m + 1) f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) b' d) •
          monomialFun F b')) ⟨a', ha'⟩ =
      if b' = a' then
        polyCoeff F (m + 1) f (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d)
      else 0 := by
    intro b' hb'
    have hmon : monomialFun F b' = monomialFunBasis F m ⟨b', hb'⟩ :=
      (monomialFunBasis_apply F m ⟨b', hb'⟩).symm
    rw [map_smul, Finsupp.smul_apply, hmon, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hba : b' = a'
    · subst hba
      simp
    · have hne : (⟨b', hb'⟩ : {i // i ∈ reducedExponents (Fintype.card F) m}) ≠ ⟨a', ha'⟩ :=
        fun h ↦ hba (congrArg Subtype.val h)
      simp [hba, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [ha']

private lemma upShadow_leadingExpSet_le_ncard_subcodeSupport (F : Type*) [Field F] [Fintype F] :
    ∀ (m : ℕ) (D : Submodule F ((Fin m → F) → F)),
      #(upShadow (Fintype.card F) m (leadingExpSet F m D)) ≤ (subcodeSupport D).ncard
  | 0, D => by
      classical
      by_cases hD : D = ⊥
      · subst hD
        have hemp : leadingExpSet F 0 ⊥ = ∅ := by
          ext a
          simp only [mem_leadingExpSet_iff, Submodule.mem_bot, Finset.notMem_empty,
            iff_false, not_and]
          rintro _ ⟨f, rfl, hne, _⟩
          exact hne rfl
        have hemp2 : upShadow (Fintype.card F) 0 ∅ = ∅ := by
          ext u; simp [upShadow]
        simp [hemp, hemp2]
      · rw [Submodule.eq_bot_iff, not_forall] at hD
        rcases hD with ⟨f, hf⟩
        rw [not_imp] at hf
        rcases hf with ⟨hf_mem, hf_ne⟩
        have hx0 : f (fun i ↦ i.elim0) ≠ 0 := by
          intro h0
          apply hf_ne
          ext x
          have hx_eq : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
          rwa [hx_eq]
        have hsupp_univ : subcodeSupport D = Set.univ := by
          ext x
          simp only [mem_subcodeSupport, Set.mem_univ, iff_true]
          have hx_eq : x = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
          exact ⟨f, hf_mem, hx_eq ▸ hx0⟩
        rw [hsupp_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, pow_zero]
        have hsub : #(upShadow (Fintype.card F) 0 (leadingExpSet F 0 D)) ≤
            #(reducedExponents (Fintype.card F) 0) := Finset.card_filter_le _ _
        rw [card_reducedExponents, pow_zero] at hsub
        exact hsub
  | m + 1, D => by
      classical
      let q := Fintype.card F
      let Nc : ℕ → Submodule F ((Fin m → F) → F) := fun c ↦
        Submodule.span F
          {g : (Fin m → F) → F | ∃ f ∈ D, f ≠ 0 ∧
            (leadingExp F (m + 1) f) (Fin.last m) ≤ c ∧
            g = lastVarCoeff F f ((leadingExp F (m + 1) f) (Fin.last m))}
      have hslice_sub : ∀ c < q,
          ((reducedExponents q m).filter fun a' ↦
            ∃ d ≤ c, Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d ∈
              leadingExpSet F (m + 1) D) ⊆
          leadingExpSet F m (Nc c) := by
        intro c _ a' ha'
        simp only [Finset.mem_filter, mem_leadingExpSet_iff] at ha' ⊢
        rcases ha' with ⟨ha'_red, d, hdc, ha_red, f, hfD, hf_ne, ha_eq⟩
        let g := lastVarCoeff F f d
        have hd_eq : (leadingExp F (m + 1) f) (Fin.last m) = d := by
          rw [ha_eq, Fin.snoc_last]
        have hg_mem : g ∈ Nc c := by
          refine Submodule.subset_span ?_
          exact ⟨f, hfD, hf_ne, by omega, by simp [g, hd_eq]⟩
        have hg_coeff : polyCoeff F m g a' ≠ 0 := by
          rw [polyCoeff_lastVarCoeff f d ha'_red]
          have hspec := (leadingExp_spec hf_ne).1.2
          rwa [ha_eq] at hspec
        have hg_ne : g ≠ 0 := fun hg0 ↦ hg_coeff (by simp [polyCoeff, hg0])
        have hlead_g : leadingExp F m g = a' := by
          have hg_spec := leadingExp_spec hg_ne
          have hle1 := hg_spec.2 a' ha'_red hg_coeff
          have hle2 : radixVal q m (leadingExp F m g) ≤ radixVal q m a' := by
            have hcoeff_snoc : polyCoeff F (m + 1) f
                (Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) (leadingExp F m g) d) ≠ 0 := by
              rw [← polyCoeff_lastVarCoeff f d hg_spec.1.1]
              exact hg_spec.1.2
            have hsnoc_red : Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) (leadingExp F m g) d ∈
                reducedExponents q (m + 1) := by
              rw [mem_reducedExponents_iff]
              refine Fin.lastCases
                (by simpa using (mem_reducedExponents_iff.mp ha_red) (Fin.last m))
                (fun j ↦ by simpa using (mem_reducedExponents_iff.mp hg_spec.1.1) j)
            have hf_spec := (leadingExp_spec hf_ne).2 _ hsnoc_red hcoeff_snoc
            rw [ha_eq, radixVal_snoc, radixVal_snoc] at hf_spec
            change radixVal (Fintype.card F) m (leadingExp F m g) ≤
              radixVal (Fintype.card F) m a'
            omega
          exact radixVal_injective m (mem_reducedExponents_iff.mp hg_spec.1.1)
            (mem_reducedExponents_iff.mp ha'_red) (le_antisymm hle2 hle1)
        exact ⟨ha'_red, g, hg_mem, hg_ne, hlead_g⟩
      have hlead_red : leadingExpSet F (m + 1) D ⊆ reducedExponents q (m + 1) := by
        intro a ha
        exact (mem_leadingExpSet_iff.mp ha).1
      rw [upShadow_succ_decompose q m hlead_red]
      have hstep1 : ∑ c ∈ Finset.range q,
          #(upShadow q m ((reducedExponents q m).filter fun a' ↦
            ∃ d ≤ c, Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) a' d ∈
              leadingExpSet F (m + 1) D)) ≤
          ∑ c ∈ Finset.range q, (subcodeSupport (Nc c)).ncard := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        exact le_trans (Finset.card_le_card (upShadow_mono (hslice_sub c hc)))
          (upShadow_leadingExpSet_le_ncard_subcodeSupport F m (Nc c))
      refine le_trans hstep1 ?_
      let fiber : (Fin m → F) → Finset F := fun x' ↦
        Finset.univ.filter fun α : F ↦ Fin.snoc x' α ∈ subcodeSupport D
      have hfiber_bound : ∀ (c : ℕ) (hc : c < q) (x' : Fin m → F),
          x' ∈ subcodeSupport (Nc c) → q - c ≤ #(fiber x') := by
        intro c hc x' hx'
        rw [mem_subcodeSupport] at hx'
        rcases hx' with ⟨g, hg_mem, hgx'⟩
        have hex_f : ∃ f ∈ D, f ≠ 0 ∧ (leadingExp F (m + 1) f) (Fin.last m) ≤ c ∧
            lastVarCoeff F f ((leadingExp F (m + 1) f) (Fin.last m)) x' ≠ 0 := by
          by_contra hno
          push Not at hno
          have h0 : g x' = 0 := by
            clear hgx'
            induction hg_mem using Submodule.span_induction with
            | mem h hh =>
              rcases hh with ⟨f, hfD, hf_ne, hd_le, rfl⟩
              exact hno f hfD hf_ne hd_le
            | zero => rfl
            | add a b _ _ iha ihb => simp [iha, ihb]
            | smul c' a _ iha => simp [iha]
          exact hgx' h0
        rcases hex_f with ⟨f, hfD, hf_ne, hd_le, hsc_ne⟩
        let d := (leadingExp F (m + 1) f) (Fin.last m)
        let polyF : Polynomial F :=
          ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (lastVarCoeff F f k x')
        have hpolyF_eval : ∀ α : F, Polynomial.eval α polyF = f (Fin.snoc x' α) := by
          intro α
          have heval_sum : ∀ (s : Finset ℕ) (φ : ℕ → Polynomial F),
              Polynomial.eval α (∑ k ∈ s, φ k) = ∑ k ∈ s, Polynomial.eval α (φ k) := by
            intro s φ
            induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih => simp [Finset.sum_insert hk, ih]
          dsimp only [polyF]
          rw [heval_sum]
          have hf_exp : f (Fin.snoc x' α) =
              ∑ b ∈ reducedExponents q (m + 1),
                polyCoeff F (m + 1) f b * monomialFun F b (Fin.snoc x' α) := by
            conv_lhs => rw [eq_sum_polyCoeff_monomialFun (m + 1) f]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hf_exp]
          let emb : (ℕ × (Fin m → ℕ)) → (Fin (m + 1) → ℕ) :=
            fun p ↦ Fin.snoc (α := fun _ : Fin (m + 1) ↦ ℕ) p.2 p.1
          have hemb_inj : Set.InjOn emb ↑(Finset.range q ×ˢ reducedExponents q m) := by
            intro p₁ _ p₂ _ heq
            refine Prod.ext (by simpa [emb] using congrFun heq (Fin.last m))
              (funext fun j ↦ by simpa [emb] using congrFun heq j.castSucc)
          have hemb_img : (Finset.range q ×ˢ reducedExponents q m).image emb =
              reducedExponents q (m + 1) := by
            ext b
            simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range,
              mem_reducedExponents_iff, emb]
            constructor
            · rintro ⟨⟨k, b'⟩, ⟨hk, hb'⟩, rfl⟩
              exact Fin.lastCases (by simpa using hk) (fun j ↦ by simpa using hb' j)
            · intro hb
              refine ⟨⟨b (Fin.last m), fun j ↦ b j.castSucc⟩,
                ⟨hb (Fin.last m), fun j ↦ hb j.castSucc⟩, ?_⟩
              ext idx
              refine Fin.lastCases (by simp) (fun j ↦ by simp) idx
          rw [← hemb_img, Finset.sum_image hemb_inj, Finset.sum_product]
          have hzero_gt : ∀ k ∈ Finset.range q, k ∉ Finset.range (d + 1) →
              (∑ b' ∈ reducedExponents q m,
                polyCoeff F (m + 1) f (emb (k, b')) *
                  monomialFun F (emb (k, b')) (Fin.snoc x' α)) = 0 := by
            intro k hk hnot
            rw [Finset.mem_range] at hk hnot
            refine Finset.sum_eq_zero fun b' hb' ↦ ?_
            have hcoeff0 : polyCoeff F (m + 1) f (emb (k, b')) = 0 := by
              by_contra hne
              have hsnoc_red : emb (k, b') ∈ reducedExponents q (m + 1) := by
                rw [mem_reducedExponents_iff]
                refine Fin.lastCases (by simpa [emb] using hk)
                  (fun j ↦ by simpa [emb] using (mem_reducedExponents_iff.mp hb') j)
              have hle := (leadingExp_spec hf_ne).2 _ hsnoc_red hne
              dsimp only [emb] at hle
              rw [radixVal_snoc] at hle
              have hlead_lt : radixVal q (m + 1) (leadingExp F (m + 1) f) < (d + 1) * q ^ m := by
                have hspec := (leadingExp_spec hf_ne).1
                have hpref := radixVal_lt_pow m (fun j ↦
                  (mem_reducedExponents_iff.mp hspec.1) j.castSucc)
                have hsnoc_eq : leadingExp F (m + 1) f =
                    Fin.snoc (fun j ↦ (leadingExp F (m + 1) f) j.castSucc) d := by
                  ext idx; refine Fin.lastCases (by simp [d]) (fun j ↦ by simp) idx
                rw [hsnoc_eq, radixVal_snoc]
                have hmul : d * q ^ m + q ^ m = (d + 1) * q ^ m := by ring
                change d * Fintype.card F ^ m +
                    radixVal (Fintype.card F) m (fun j ↦ (leadingExp F (m + 1) f) j.castSucc) <
                  (d + 1) * Fintype.card F ^ m
                change d * Fintype.card F ^ m + Fintype.card F ^ m =
                  (d + 1) * Fintype.card F ^ m at hmul
                omega
              have h1 : (d + 1) * q ^ m ≤ k * q ^ m := Nat.mul_le_mul_right _ (by omega)
              dsimp [q] at hlead_lt h1
              omega
            rw [hcoeff0, zero_mul]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ q)) hzero_gt]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.eval_monomial, lastVarCoeff, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          dsimp only [emb]
          rw [monomialFun_apply, monomialFun_apply, Fin.prod_univ_castSucc, Fin.snoc_last]
          simp only [smul_eq_mul, Fin.snoc_castSucc, Fin.snoc_last]
          ring
        have hpolyF_ne : polyF ≠ 0 := by
          intro h0
          have hcoeff_sum : ∀ (s : Finset ℕ) (φ : ℕ → Polynomial F),
              (∑ k ∈ s, φ k).coeff d = ∑ k ∈ s, (φ k).coeff d := by
            intro s φ
            induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih => simp [Finset.sum_insert hk]
          have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff d) h0
          dsimp only [polyF] at hcoeff
          rw [hcoeff_sum, Polynomial.coeff_zero] at hcoeff
          rw [Finset.sum_eq_single d
            (fun k _ hne ↦ by simp [Polynomial.coeff_monomial, hne])
            (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)] at hcoeff
          simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hcoeff
          exact hsc_ne hcoeff
        have hpolyF_deg : polyF.natDegree ≤ d := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
        have hcompl : Finset.univ \ fiber x' ⊆ polyF.roots.toFinset := by
          intro α hα
          simp only [fiber, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
            mem_subcodeSupport, true_and] at hα
          have h0 : Polynomial.eval α polyF = 0 := by
            rw [hpolyF_eval]
            by_contra hne
            exact hα ⟨f, hfD, hne⟩
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpolyF_ne).mpr h0)
        have hcard1 := Finset.card_le_card hcompl
        have hcard2 := le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' polyF)
        have hcard3 : #(Finset.univ \ fiber x') = q - #(fiber x') := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      have hncard_Nc : ∀ c < q,
          (subcodeSupport (Nc c)).ncard ≤
            #((Finset.univ : Finset (Fin m → F)).filter fun x' ↦ q - c ≤ #(fiber x')) := by
        intro c hc
        have hsub : subcodeSupport (Nc c) ⊆
            ((Finset.univ.filter fun x' : Fin m → F ↦ q - c ≤ #(fiber x')) :
              Set (Fin m → F)) := by
          intro x' hx'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hfiber_bound c hc x' hx'
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub
      have hsum_Nc : ∑ c ∈ Finset.range q, (subcodeSupport (Nc c)).ncard ≤
          ∑ x' : Fin m → F, #(fiber x') := by
        calc
          ∑ c ∈ Finset.range q, (subcodeSupport (Nc c)).ncard
            ≤ ∑ c ∈ Finset.range q,
                #((Finset.univ : Finset (Fin m → F)).filter fun x' ↦ q - c ≤ #(fiber x')) := by
              refine Finset.sum_le_sum fun c hc ↦ hncard_Nc c (Finset.mem_range.mp hc)
          _ = ∑ c ∈ Finset.range q, ∑ x' : Fin m → F, if q - c ≤ #(fiber x') then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              simp only [Finset.card_filter]
          _ = ∑ x' : Fin m → F, ∑ c ∈ Finset.range q, if q - c ≤ #(fiber x') then 1 else 0 :=
              Finset.sum_comm
          _ ≤ ∑ x' : Fin m → F, #(fiber x') := by
              refine Finset.sum_le_sum fun x' _ ↦ ?_
              have hle_q : #(fiber x') ≤ q := by
                calc
                  #(fiber x') ≤ #(Finset.univ : Finset F) := Finset.card_filter_le _ _
                  _ = q := by rw [Finset.card_univ]
              have hsub_Ico : ((Finset.range q).filter fun c ↦ q - c ≤ #(fiber x')) ⊆
                  Finset.Ico (q - #(fiber x')) q := by
                intro c hc
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hc ⊢
                omega
              have hcard_Ico : #(Finset.Ico (q - #(fiber x')) q) = q - (q - #(fiber x')) :=
                Nat.card_Ico _ _
              rw [← Finset.card_filter]
              have hle_Ico := Finset.card_le_card hsub_Ico
              omega
      have hsum_fiber : ∑ x' : Fin m → F, #(fiber x') = (subcodeSupport D).ncard := by
        let suppFin : Finset (Fin (m + 1) → F) :=
          Finset.univ.filter fun x ↦ x ∈ subcodeSupport D
        have hncard_eq : (subcodeSupport D).ncard = #suppFin := by
          have hset : (suppFin : Set (Fin (m + 1) → F)) = subcodeSupport D := by
            ext x; simp [suppFin]
          rw [← hset, Set.ncard_coe_finset]
        rw [hncard_eq]
        have hbij : #suppFin = #(Finset.univ.sigma fiber) := by
          refine Finset.card_bij
            (fun (x : Fin (m + 1) → F) _ ↦ ⟨fun j ↦ x j.castSucc, x (Fin.last m)⟩)
            (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
          · simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_sigma, Finset.mem_univ, fiber, Finset.mem_filter, true_and]
            convert hx using 1
            ext k
            refine Fin.lastCases (by simp) (fun j ↦ by simp) k
          · have h1 := congrArg Sigma.fst heq
            have h2 := congrArg Sigma.snd heq
            dsimp at h1 h2
            ext k
            refine Fin.lastCases h2 (fun j ↦ congrFun h1 j) k
          · simp only [Finset.mem_sigma, Finset.mem_univ, fiber, Finset.mem_filter, true_and] at hp
            refine ⟨Fin.snoc p.1 p.2, ?_, ?_⟩
            · simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hp
            · refine Sigma.ext (funext fun j ↦ by simp) (by simp)
        rw [hbij, Finset.card_sigma]
      exact le_trans hsum_Nc (le_of_eq hsum_fiber)

/-- **Monomial footprint bound (Heijnen–Pellikaan)**: every $t$-dimensional subcode
$D \le \mathrm{RM}_q(r, m)$ admits a $t$-element set
$A \subseteq \mathrm{reducedExponentsLE}\, q\, r\, m$ of reduced exponents such that
$|\mathrm{UpShadow}(A)| \le |\mathrm{supp}(D)|$. -/
theorem upShadow_card_le_ncard_subcodeSupport (F : Type*) [Field F] [Fintype F]
    (m r : ℕ) (D : Submodule F ((Fin m → F) → F))
    (hD : D ≤ reedMullerCode F (r : ℤ) m) :
    ∃ A : Finset (Fin m → ℕ),
      A ⊆ reducedExponentsLE (Fintype.card F) (r : ℤ) m ∧
      #A = Module.finrank F D ∧
      #(upShadow (Fintype.card F) m A) ≤ (subcodeSupport D).ncard := by
  classical
  have hlead_sub : leadingExpSet F m D ⊆ reducedExponentsLE (Fintype.card F) (r : ℤ) m := by
    intro a ha
    rcases mem_leadingExpSet_iff.mp ha with ⟨_, f, hfD, hf_ne, rfl⟩
    exact polyCoeff_ne_zero_mem_reducedExponentsLE (hD hfD) (leadingExp_spec hf_ne).1.2
  rcases Finset.exists_subset_card_eq (finrank_le_card_leadingExpSet D) with ⟨A, hA_sub, hA_card⟩
  refine ⟨A, Finset.Subset.trans hA_sub hlead_sub, hA_card, ?_⟩
  exact le_trans (Finset.card_le_card (upShadow_mono hA_sub))
    (upShadow_leadingExpSet_le_ncard_subcodeSupport F m D)

private def mk2 (a b : ℕ) : Fin 2 → ℕ := ![a, b]

private lemma eq_mk2 (p : Fin 2 → ℕ) : p = mk2 (p 0) (p 1) := by
  ext k
  fin_cases k <;> rfl

private lemma mk2_injective {a₁ b₁ a₂ b₂ : ℕ} (h : mk2 a₁ b₁ = mk2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrFun h 0, congrFun h 1⟩

/-- Two-dimensional Clements–Lindström adjacent-row balancing bound: for any downward-closed
subset $F \subseteq \{0, \ldots, q - 1\}^2$ and threshold $W' \in \mathbb{N}$, the initial
segment $\{p \in \{0, \ldots, q - 1\}^2 \mid p_1 q + p_0 < \#F\}$ of cardinality $\#F$ maximizes
the number of pairs $(p_0, p_1)$ with $p_0 + p_1 \ge W'$. -/
theorem twoDim_radix_weight_count_ge : ∀ (q : ℕ) (F : Finset (Fin 2 → ℕ)),
    F ⊆ reducedExponents q 2 →
    (∀ u ∈ F, ∀ v : Fin 2 → ℕ, (∀ i, v i ≤ u i) → v ∈ F) →
    ∀ W' : ℕ,
      #(F.filter fun p ↦ W' ≤ p 0 + p 1) ≤
        #(((reducedExponents q 2).filter fun p ↦ p 1 * q + p 0 < #F).filter fun p ↦
          W' ≤ p 0 + p 1)
  | 0, F, hF_sub, _, W' => by
      have hF0 : #F = 0 := Nat.le_zero.mp (by
        calc
          #F ≤ #(reducedExponents 0 2) := Finset.card_le_card hF_sub
          _ = 0 := by simp [card_reducedExponents])
      have hemp : F = ∅ := Finset.card_eq_zero.mp hF0
      subst hemp
      simp
  | q + 1, F, hF_sub, hF_down, W' => by
      classical
      suffices hind : ∀ (N : ℕ) (G : Finset (Fin 2 → ℕ)),
          G ⊆ reducedExponents (q + 1) 2 →
          (∀ u ∈ G, ∀ v : Fin 2 → ℕ, (∀ i, v i ≤ u i) → v ∈ G) →
          #G = N →
          ∀ W : ℕ,
            #(G.filter fun p ↦ W ≤ p 0 + p 1) ≤
              #(((reducedExponents (q + 1) 2).filter fun p ↦ p 1 * (q + 1) + p 0 < N).filter
                fun p ↦ W ≤ p 0 + p 1) from
        hind #F F hF_sub hF_down rfl W'
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih_N =>
        intro G hG_sub hG_down hGN W
        let R := (reducedExponents (q + 1) 2).filter fun p ↦ p 1 * (q + 1) + p 0 < N
        have hpeel : ∀ (H : Finset (Fin 2 → ℕ)),
            H ⊆ reducedExponents (q + 1) 2 →
            (∀ u ∈ H, ∀ v : Fin 2 → ℕ, (∀ i, v i ≤ u i) → v ∈ H) →
            #H = N →
            (∀ a < q + 1, mk2 a 0 ∈ H) →
            #(H.filter fun p ↦ W ≤ p 0 + p 1) ≤ #(R.filter fun p ↦ W ≤ p 0 + p 1) := by
          intro H hH_sub hH_down hHN hbot
          let G' := (reducedExponents (q + 1) 2).filter fun p ↦ mk2 (p 0) (p 1 + 1) ∈ H
          have hG'_sub : G' ⊆ reducedExponents (q + 1) 2 := Finset.filter_subset _ _
          have hG'_down : ∀ u ∈ G', ∀ v : Fin 2 → ℕ, (∀ i, v i ≤ u i) → v ∈ G' := by
            intro u hu v hle
            simp only [G', Finset.mem_filter, mem_reducedExponents_iff] at hu ⊢
            refine ⟨fun i ↦ lt_of_le_of_lt (hle i) (hu.1 i), ?_⟩
            refine hH_down _ hu.2 _ fun i ↦ ?_
            fin_cases i
            · simpa [mk2] using hle 0
            · have h1 := hle 1; simp [mk2]; omega
          have hG_split : H =
              ((Finset.range (q + 1)).image fun a ↦ mk2 a 0) ∪
                (G'.image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, G', Finset.mem_filter,
              mem_reducedExponents_iff]
            constructor
            · intro hp
              have hp_red := mem_reducedExponents_iff.mp (hH_sub hp)
              rcases Nat.eq_zero_or_pos (p 1) with hp1 | hp1_pos
              · left
                refine ⟨p 0, hp_red 0, ?_⟩
                ext i; fin_cases i <;> simp [mk2, hp1]
              · right
                refine ⟨mk2 (p 0) (p 1 - 1), ⟨fun i ↦ by
                  fin_cases i
                  · simpa [mk2] using hp_red 0
                  · have := hp_red 1; simp [mk2]; omega, ?_⟩, ?_⟩
                · simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  have heq : mk2 (p 0) (p 1 - 1 + 1) = p := by
                    ext i; fin_cases i <;> simp [mk2]; omega
                  dsimp [mk2] at heq
                  rwa [heq]
                · ext i; fin_cases i <;> simp [mk2]; omega
            · rintro (⟨a, ha, rfl⟩ | ⟨p', ⟨_, hpG⟩, rfl⟩)
              · exact hbot a ha
              · exact hpG
          have hdisj : Disjoint ((Finset.range (q + 1)).image fun a ↦ mk2 a 0)
              (G'.image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨p', _, heq⟩
            have h0 := (mk2_injective heq).2
            omega
          have hG_card : #H = (q + 1) + #G' := by
            rw [hG_split, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (fun _ _ h ↦ (mk2_injective h).1),
              Finset.card_range,
              Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
                have h1 := mk2_injective h
                ext i; fin_cases i <;> simp [h1.1]; omega)]
          have hG'_le : #G' ≤ N := by omega
          have hG_wt : #(H.filter fun p ↦ W ≤ p 0 + p 1) =
              #((Finset.range (q + 1)).filter fun a ↦ W ≤ a) +
                #(G'.filter fun p ↦ W - 1 ≤ p 0 + p 1) := by
            have hfil : H.filter (fun p ↦ W ≤ p 0 + p 1) =
                (((Finset.range (q + 1)).filter fun a ↦ W ≤ a).image fun a ↦ mk2 a 0) ∪
                  ((G'.filter fun p ↦ W - 1 ≤ p 0 + p 1).image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
              rw [hG_split, Finset.filter_union]
              congr 1
              · ext p
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
                constructor
                · rintro ⟨⟨a, ha, rfl⟩, hW⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hW
                  exact ⟨a, ⟨ha, by omega⟩, rfl⟩
                · rintro ⟨a, ⟨ha, hW⟩, rfl⟩
                  refine ⟨⟨a, ha, rfl⟩, ?_⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
              · ext p
                simp only [Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨⟨p', hp', rfl⟩, hW⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hW
                  exact ⟨p', ⟨hp', by omega⟩, rfl⟩
                · rintro ⟨p', ⟨hp', hW⟩, rfl⟩
                  refine ⟨⟨p', hp', rfl⟩, ?_⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
            rw [hfil, Finset.card_union_of_disjoint (hdisj.mono
              (Finset.image_subset_image (Finset.filter_subset _ _))
              (Finset.image_subset_image (Finset.filter_subset _ _))),
              Finset.card_image_of_injective _ (fun _ _ h ↦ (mk2_injective h).1),
              Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
                have h1 := mk2_injective h
                ext i; fin_cases i <;> simp [h1.1]; omega)]
          let R' := (reducedExponents (q + 1) 2).filter fun p ↦ p 1 * (q + 1) + p 0 < #G'
          have hR_split : R =
              ((Finset.range (q + 1)).image fun a ↦ mk2 a 0) ∪
                (R'.image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
            ext p
            simp only [R, R', Finset.mem_filter, mem_reducedExponents_iff, Finset.mem_union,
              Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨hp_red, hp_lt⟩
              rcases Nat.eq_zero_or_pos (p 1) with hp1 | hp1_pos
              · left
                refine ⟨p 0, hp_red 0, ?_⟩
                ext i; fin_cases i <;> simp [mk2, hp1]
              · right
                refine ⟨mk2 (p 0) (p 1 - 1), ⟨fun i ↦ by
                  fin_cases i
                  · simpa [mk2] using hp_red 0
                  · have := hp_red 1; simp [mk2]; omega, ?_⟩, ?_⟩
                · simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  have hmul : p 1 * (q + 1) = (p 1 - 1) * (q + 1) + (q + 1) := by
                    have h1 : p 1 = (p 1 - 1) + 1 := by omega
                    conv_lhs => rw [h1]
                    ring
                  omega
                · ext i; fin_cases i <;> simp [mk2]; omega
            · rintro (⟨a, ha, rfl⟩ | ⟨p', ⟨hp_red, hp_lt⟩, rfl⟩)
              · refine ⟨fun i ↦ by fin_cases i <;> simp [mk2, ha], ?_⟩
                simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                omega
              · refine ⟨fun i ↦ by
                  fin_cases i
                  · simpa [mk2] using hp_red 0
                  · dsimp [mk2]
                    have hp_red1 := hp_red 1
                    have hmul : (p' 1 + 1) * (q + 1) = p' 1 * (q + 1) + q + 1 := by ring
                    have hN_sq : N ≤ (q + 1) * (q + 1) := by
                      have := Finset.card_le_card hH_sub
                      rw [hHN, card_reducedExponents] at this
                      simpa [sq] using this
                    have hq_sq : (q + 1) * (q + 1) = q * (q + 1) + (q + 1) := by ring
                    by_cases hp'1 : p' 1 = q
                    · rw [hp'1] at hp_lt; omega
                    · omega, ?_⟩
                simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
                have hmul : (p' 1 + 1) * (q + 1) = p' 1 * (q + 1) + q + 1 := by ring
                change (p' 1 + 1) * (q + 1) + p' 0 < N
                omega
          have hdisj_R : Disjoint ((Finset.range (q + 1)).image fun a ↦ mk2 a 0)
              (R'.image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨p', _, heq⟩
            have h0 := (mk2_injective heq).2
            omega
          have hR_wt : #(R.filter fun p ↦ W ≤ p 0 + p 1) =
              #((Finset.range (q + 1)).filter fun a ↦ W ≤ a) +
                #(R'.filter fun p ↦ W - 1 ≤ p 0 + p 1) := by
            have hfil : R.filter (fun p ↦ W ≤ p 0 + p 1) =
                (((Finset.range (q + 1)).filter fun a ↦ W ≤ a).image fun a ↦ mk2 a 0) ∪
                  ((R'.filter fun p ↦ W - 1 ≤ p 0 + p 1).image fun p ↦ mk2 (p 0) (p 1 + 1)) := by
              rw [hR_split, Finset.filter_union]
              congr 1
              · ext p
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
                constructor
                · rintro ⟨⟨a, ha, rfl⟩, hW⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hW
                  exact ⟨a, ⟨ha, by omega⟩, rfl⟩
                · rintro ⟨a, ⟨ha, hW⟩, rfl⟩
                  refine ⟨⟨a, ha, rfl⟩, ?_⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
              · ext p
                simp only [Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨⟨p', hp', rfl⟩, hW⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hW
                  exact ⟨p', ⟨hp', by omega⟩, rfl⟩
                · rintro ⟨p', ⟨hp', hW⟩, rfl⟩
                  refine ⟨⟨p', hp', rfl⟩, ?_⟩
                  simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
            rw [hfil, Finset.card_union_of_disjoint (hdisj_R.mono
              (Finset.image_subset_image (Finset.filter_subset _ _))
              (Finset.image_subset_image (Finset.filter_subset _ _))),
              Finset.card_image_of_injective _ (fun _ _ h ↦ (mk2_injective h).1),
              Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
                have h1 := mk2_injective h
                ext i; fin_cases i <;> simp [h1.1]; omega)]
          have hih := ih_N #G' (by omega) G' hG'_sub hG'_down rfl (W - 1)
          rw [hG_wt, hR_wt]
          exact Nat.add_le_add_left hih _
        by_cases hbot : ∀ a < q + 1, mk2 a 0 ∈ G
        · exact hpeel G hG_sub hG_down hGN hbot
        · by_cases hcol : ∀ b < q + 1, mk2 0 b ∈ G
          · let tr : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun p ↦ mk2 (p 1) (p 0)
            have htr_inv : ∀ p, tr (tr p) = p := fun p ↦ by
              ext i; fin_cases i <;> simp [tr, mk2]
            have htr_inj : Function.Injective tr := fun p₁ p₂ h ↦ by
              rw [← htr_inv p₁, ← htr_inv p₂, h]
            let G_tr := G.image tr
            have hG_tr_sub : G_tr ⊆ reducedExponents (q + 1) 2 := by
              intro p hp
              rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
              have hu_red := mem_reducedExponents_iff.mp (hG_sub hu)
              rw [mem_reducedExponents_iff]
              intro i; fin_cases i <;> simp [tr, mk2, hu_red 0, hu_red 1]
            have hG_tr_down : ∀ u ∈ G_tr, ∀ v : Fin 2 → ℕ, (∀ i, v i ≤ u i) → v ∈ G_tr := by
              intro u hu v hle
              rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
              refine Finset.mem_image.mpr ⟨tr v, hG_down u₀ hu₀ (tr v) fun i ↦ ?_, htr_inv v⟩
              fin_cases i
              · simpa [tr, mk2] using hle 1
              · simpa [tr, mk2] using hle 0
            have hG_tr_card : #G_tr = N :=
              (Finset.card_image_of_injective _ htr_inj).trans hGN
            have hG_tr_wt : #(G_tr.filter fun p ↦ W ≤ p 0 + p 1) =
                #(G.filter fun p ↦ W ≤ p 0 + p 1) := by
              have hfil : G_tr.filter (fun p ↦ W ≤ p 0 + p 1) =
                  (G.filter fun p ↦ W ≤ p 0 + p 1).image tr := by
                ext p
                simp only [G_tr, Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨⟨u, hu, rfl⟩, hW⟩
                  simp only [tr, mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one] at hW
                  exact ⟨u, ⟨hu, by omega⟩, rfl⟩
                · rintro ⟨u, ⟨hu, hW⟩, rfl⟩
                  refine ⟨⟨u, hu, rfl⟩, ?_⟩
                  simp only [tr, mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
              rw [hfil, Finset.card_image_of_injective _ htr_inj]
            have hbot_tr : ∀ a < q + 1, mk2 a 0 ∈ G_tr := by
              intro a ha
              refine Finset.mem_image.mpr ⟨mk2 0 a, hcol a ha, ?_⟩
              ext i; fin_cases i <;> simp [tr, mk2]
            rw [← hG_tr_wt]
            exact hpeel G_tr hG_tr_sub hG_tr_down hG_tr_card hbot_tr
          · push Not at hbot hcol
            rcases hbot with ⟨a₀, ha₀_lt, ha₀_not⟩
            rcases hcol with ⟨b₀, hb₀_lt, hb₀_not⟩
            have hG_sub_q : G ⊆ reducedExponents q 2 := by
              intro p hp
              rw [mem_reducedExponents_iff]
              intro i
              fin_cases i
              · by_contra hge
                change ¬ p 0 < q at hge
                apply ha₀_not
                refine hG_down p hp (mk2 a₀ 0) fun k ↦ ?_
                fin_cases k <;> simp [mk2]; omega
              · by_contra hge
                change ¬ p 1 < q at hge
                apply hb₀_not
                refine hG_down p hp (mk2 0 b₀) fun k ↦ ?_
                fin_cases k <;> simp [mk2]; omega
            have hih_q := twoDim_radix_weight_count_ge q G hG_sub_q hG_down W
            rw [hGN] at hih_q
            let R_q := (reducedExponents q 2).filter fun p ↦ p 1 * q + p 0 < N
            let D1 := R_q \ R
            let D2 := R \ R_q
            have hD1_eq_D2_card : #D1 = #D2 := by
              have hN_sq : N ≤ q * q := by
                have := Finset.card_le_card hG_sub_q
                rw [hGN, card_reducedExponents] at this
                simpa [sq] using this
              have hR_q_card : #R_q = N := by
                rcases Nat.eq_zero_or_pos N with rfl | hN_pos
                · simp [R_q]
                · have hq0 : 0 < q := by
                    by_contra hq0
                    have : q = 0 := by omega
                    subst this; omega
                  have hbij : R_q = (Finset.range N).image fun k ↦ mk2 (k % q) (k / q) := by
                    ext p
                    simp only [R_q, Finset.mem_filter, mem_reducedExponents_iff, Finset.mem_image,
                      Finset.mem_range]
                    constructor
                    · rintro ⟨hp_red, hp_lt⟩
                      refine ⟨p 1 * q + p 0, hp_lt, ?_⟩
                      have h0 : (p 1 * q + p 0) % q = p 0 := by
                        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
                          Nat.mod_eq_of_lt (hp_red 0)]
                      have h1 : (p 1 * q + p 0) / q = p 1 := by
                        rw [mul_comm, Nat.mul_add_div hq0, Nat.div_eq_of_lt (hp_red 0), add_zero]
                      ext i; fin_cases i <;> simp [mk2, h0, h1]
                    · rintro ⟨k, hk, rfl⟩
                      have hk_div : k / q < q :=
                        (Nat.div_lt_iff_lt_mul hq0).mpr (lt_of_lt_of_le hk hN_sq)
                      refine ⟨fun i ↦ by fin_cases i <;> simp [mk2, Nat.mod_lt _ hq0, hk_div], ?_⟩
                      simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val_fin_one]
                      rw [mul_comm, Nat.div_add_mod]
                      exact hk
                  rw [hbij, Finset.card_image_of_injOn ?_, Finset.card_range]
                  intro k₁ hk₁ k₂ hk₂ heq
                  have h0 := (mk2_injective heq).1
                  have h1 := (mk2_injective heq).2
                  rw [← Nat.div_add_mod k₁ q, ← Nat.div_add_mod k₂ q, h0, h1]
              have hR_card : #R = N := by
                have hN_sq1 : N ≤ (q + 1) * (q + 1) := by nlinarith
                have hbij : R = (Finset.range N).image fun k ↦ mk2 (k % (q + 1)) (k / (q + 1)) := by
                  ext p
                  simp only [R, Finset.mem_filter, mem_reducedExponents_iff, Finset.mem_image,
                    Finset.mem_range]
                  constructor
                  · rintro ⟨hp_red, hp_lt⟩
                    refine ⟨p 1 * (q + 1) + p 0, hp_lt, ?_⟩
                    have h0 : (p 1 * (q + 1) + p 0) % (q + 1) = p 0 := by
                      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
                        Nat.mod_eq_of_lt (hp_red 0)]
                    have h1 : (p 1 * (q + 1) + p 0) / (q + 1) = p 1 := by
                      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos q),
                        Nat.div_eq_of_lt (hp_red 0), add_zero]
                    ext i; fin_cases i <;> simp [mk2, h0, h1]
                  · rintro ⟨k, hk, rfl⟩
                    have hk_div : k / (q + 1) < q + 1 :=
                      (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr (lt_of_lt_of_le hk hN_sq1)
                    refine ⟨fun i ↦ by fin_cases i <;>
                      simp [mk2, Nat.mod_lt _ (Nat.succ_pos q), hk_div], ?_⟩
                    simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val_fin_one]
                    rw [mul_comm, Nat.div_add_mod]
                    exact hk
                rw [hbij, Finset.card_image_of_injOn ?_, Finset.card_range]
                intro k₁ hk₁ k₂ hk₂ heq
                have h0 := (mk2_injective heq).1
                have h1 := (mk2_injective heq).2
                rw [← Nat.div_add_mod k₁ (q + 1), ← Nat.div_add_mod k₂ (q + 1), h0, h1]
              have hc1 := Finset.card_sdiff_add_card_inter R_q R
              have hc2 := Finset.card_sdiff_add_card_inter R R_q
              rw [Finset.inter_comm] at hc2
              change #D1 + #(R_q ∩ R) = #R_q at hc1
              change #D2 + #(R_q ∩ R) = #R at hc2
              omega
            have hD1_inj : ∀ p₁ ∈ D1, ∀ p₂ ∈ D1, p₁ 0 + p₁ 1 = p₂ 0 + p₂ 1 → p₁ = p₂ := by
              intro p₁ hp₁ p₂ hp₂ hwt
              simp only [D1, Finset.mem_sdiff, R_q, R, Finset.mem_filter,
                mem_reducedExponents_iff, not_and, not_lt] at hp₁ hp₂
              rcases hp₁ with ⟨⟨h1_red, h1_lt⟩, h1_nmem⟩
              rcases hp₂ with ⟨⟨h2_red, h2_lt⟩, h2_nmem⟩
              have h1_ge : N ≤ p₁ 1 * (q + 1) + p₁ 0 :=
                h1_nmem fun i ↦ lt_trans (h1_red i) (Nat.lt_succ_self q)
              have h2_ge : N ≤ p₂ 1 * (q + 1) + p₂ 0 :=
                h2_nmem fun i ↦ lt_trans (h2_red i) (Nat.lt_succ_self q)
              have h1_eq : p₁ 1 = p₂ 1 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have h1b : p₁ 1 < q := h1_red 1
                  have h1_mul : p₁ 1 * (q + 1) + p₁ 0 = p₁ 1 * q + (p₁ 0 + p₁ 1) := by ring
                  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (h1_red 0))
                  have h2_mul : p₂ 1 * q + p₂ 0 = p₂ 1 * (q - 1) + (p₂ 0 + p₂ 1) := by
                    zify [hq1]; ring
                  have h_le : (p₁ 1 + 1) * (q - 1) ≤ p₂ 1 * (q - 1) :=
                    Nat.mul_le_mul_right (q - 1) hlt
                  have h_step : p₁ 1 * q ≤ (p₁ 1 + 1) * (q - 1) := by
                    have h1b' : p₁ 1 + 1 ≤ q := h1b
                    nlinarith [Nat.sub_add_cancel hq1]
                  omega
                · have h2b : p₂ 1 < q := h2_red 1
                  have h2_mul : p₂ 1 * (q + 1) + p₂ 0 = p₂ 1 * q + (p₂ 0 + p₂ 1) := by ring
                  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (h1_red 0))
                  have h1_mul : p₁ 1 * q + p₁ 0 = p₁ 1 * (q - 1) + (p₁ 0 + p₁ 1) := by
                    zify [hq1]; ring
                  have h_le : (p₂ 1 + 1) * (q - 1) ≤ p₁ 1 * (q - 1) :=
                    Nat.mul_le_mul_right (q - 1) hgt
                  have h_step : p₂ 1 * q ≤ (p₂ 1 + 1) * (q - 1) := by
                    have h2b' : p₂ 1 + 1 ≤ q := h2b
                    nlinarith [Nat.sub_add_cancel hq1]
                  omega
              have h0_eq : p₁ 0 = p₂ 0 := by omega
              ext i; fin_cases i <;> simp [h0_eq, h1_eq]
            have hD1_W_le_D2_W : #(D1.filter fun p ↦ W ≤ p 0 + p 1) ≤
                #(D2.filter fun p ↦ W ≤ p 0 + p 1) := by
              have hN_sq : N ≤ q * q := by
                have := Finset.card_le_card hG_sub_q
                rw [hGN, card_reducedExponents] at this
                simpa [sq] using this
              have hD2_eq : D2 = (Finset.range (N / (q + 1))).image fun b ↦ mk2 q b := by
                ext p
                simp only [D2, Finset.mem_sdiff, R, R_q, Finset.mem_filter,
                  mem_reducedExponents_iff, not_and, not_lt, Finset.mem_image, Finset.mem_range]
                constructor
                · rintro ⟨⟨hp_red, hp_lt⟩, hp_nmem⟩
                  have hp0_eq : p 0 = q := by
                    by_contra hne
                    have hp_lt_q : ∀ i, p i < q := by
                      intro i; fin_cases i
                      · have := hp_red 0; change p 0 < q + 1 at this
                        change p 0 < q; omega
                      · have hp1_lt := hp_red 1
                        by_contra hge
                        have hp1_eq : p 1 = q := by change ¬ p 1 < q at hge; omega
                        have hle_mul : q * (q + 1) ≤ p 1 * (q + 1) + p 0 := by
                          rw [hp1_eq]; omega
                        nlinarith
                    have := hp_nmem hp_lt_q
                    nlinarith
                  refine ⟨p 1, ?_, ?_⟩
                  · have hlt_div : p 1 < N / (q + 1) := by
                      have hdiv := Nat.div_add_mod N (q + 1)
                      have hrem : N % (q + 1) ≤ q :=
                        Nat.lt_succ_iff.mp (Nat.mod_lt N (Nat.succ_pos q))
                      by_contra hge
                      have hmul_le : (q + 1) * (N / (q + 1)) ≤ (q + 1) * p 1 :=
                        Nat.mul_le_mul_left (q + 1) (by omega)
                      have hp1_eq : (q + 1) * p 1 = p 1 * (q + 1) := mul_comm _ _
                      rw [hp0_eq] at hp_lt
                      omega
                    exact hlt_div
                  · ext i; fin_cases i <;> simp [mk2, hp0_eq]
                · rintro ⟨b, hb, rfl⟩
                  have hmul : (b + 1) * (q + 1) = b * (q + 1) + q + 1 := by ring
                  have hlt_sub : (b + 1) * (q + 1) ≤ N := by
                    have h1 : (q + 1) * (b + 1) ≤ (q + 1) * (N / (q + 1)) :=
                      Nat.mul_le_mul_left (q + 1) hb
                    have hdiv := Nat.div_add_mod N (q + 1)
                    have hmul_c : (b + 1) * (q + 1) = (q + 1) * (b + 1) := mul_comm _ _
                    omega
                  have hmul_b : b * (q + 1) + q < N := by omega
                  have hb_lt : b < q + 1 := by nlinarith
                  refine ⟨⟨fun i ↦ by fin_cases i <;> simp [mk2, hb_lt], ?_⟩, ?_⟩
                  · simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                      Matrix.cons_val_fin_one]
                    exact hmul_b
                  · intro h_red
                    have := h_red 0
                    simp [mk2] at this
              have hD2_card : #D2 = N / (q + 1) := by
                rw [hD2_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (mk2_injective h).2),
                  Finset.card_range]
              have hD2_mem : ∀ c < #D2, mk2 q c ∈ D2 := fun c hc ↦ by
                rw [hD2_card] at hc
                rw [hD2_eq]
                exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc)
              have hD1_max : ∀ p ∈ D1, p 0 + p 1 < q + #D2 := by
                intro p hp
                simp only [D1, Finset.mem_sdiff, R_q, R, Finset.mem_filter,
                  mem_reducedExponents_iff, not_and, not_lt] at hp
                rcases hp with ⟨⟨hp_red, hp_ltN⟩, _⟩
                have hp0 : p 0 < q := hp_red 0
                have hp1 : p 1 < q := hp_red 1
                rw [hD2_card]
                by_contra hlt
                push Not at hlt
                set k := N / (q + 1)
                have hkq : k ≤ q - 1 := by
                  have hq1_le : k * (q + 1) ≤ q * q :=
                    le_trans (Nat.div_mul_le_self N (q + 1)) hN_sq
                  have hk_lt_q : k < q := by nlinarith
                  omega
                have hlt_q1 : k < q - 1 := by
                  rcases eq_or_lt_of_le hkq with hkeq | hklt
                  · rw [hkeq] at hlt
                    have : p 0 + p 1 ≤ (q - 1) + (q - 1) := by omega
                    omega
                  · exact hklt
                have hp1_ge : k + 1 ≤ p 1 := by omega
                have hk_mul : (k + 1) * (q + 1) ≤ N := by
                  have hmul1 : (k + 1) * (q - 1) ≤ p 1 * (q - 1) :=
                    Nat.mul_le_mul_right (q - 1) hp1_ge
                  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hp0)
                  have h1 : p 1 * q + p 0 = p 1 * (q - 1) + (p 0 + p 1) := by
                    zify [hq1]; ring
                  have h2 : (k + 1) * (q + 1) = (k + 1) * (q - 1) + 2 * (k + 1) := by
                    zify [hq1]; ring
                  have h3 : 2 * (k + 1) ≤ q + k := by omega
                  omega
                have hk_lt : k < N / (q + 1) := by
                  have hdiv := Nat.div_add_mod N (q + 1)
                  have hrem : N % (q + 1) < q + 1 := Nat.mod_lt N (Nat.succ_pos q)
                  by_contra hge
                  have hmul_k : (q + 1) * (N / (q + 1)) ≤ (q + 1) * k :=
                    Nat.mul_le_mul_left (q + 1) (by omega)
                  have hk1_mul : (k + 1) * (q + 1) = (q + 1) * k + (q + 1) := by ring
                  omega
                exact lt_irrefl k hk_lt
              rcases le_or_gt W q with hW_le_q | hq_lt_W
              · calc #(D1.filter fun p ↦ W ≤ p 0 + p 1)
                    ≤ #D1 := Finset.card_filter_le _ _
                  _ = #D2 := hD1_eq_D2_card
                  _ = #(D2.filter fun p ↦ W ≤ p 0 + p 1) := by
                      congr 1
                      symm
                      rw [Finset.filter_eq_self]
                      intro p hp
                      have hp_mem : p ∈ (Finset.range (N / (q + 1))).image fun b ↦ mk2 q b := by
                        rwa [← hD2_eq]
                      rcases Finset.mem_image.mp hp_mem with ⟨b, _, rfl⟩
                      simp only [mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val_fin_one]
                      omega
              · let f_w : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun p ↦ mk2 q (p 0 + p 1 - q)
                have hf_inj : Set.InjOn f_w ↑(D1.filter fun p ↦ W ≤ p 0 + p 1) := by
                  intro p₁ hp₁ p₂ hp₂ heq
                  simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
                  have h1 := (mk2_injective heq).2
                  apply hD1_inj p₁ hp₁.1 p₂ hp₂.1
                  omega
                have hf_sub : (D1.filter fun p ↦ W ≤ p 0 + p 1).image f_w ⊆
                    D2.filter fun p ↦ W ≤ p 0 + p 1 := by
                  intro p' hp'
                  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
                  simp only [Finset.mem_filter] at hp ⊢
                  refine ⟨hD2_mem _ (by have := hD1_max p hp.1; omega), ?_⟩
                  simp only [f_w, mk2, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  omega
                calc #(D1.filter fun p ↦ W ≤ p 0 + p 1)
                    = #((D1.filter fun p ↦ W ≤ p 0 + p 1).image f_w) :=
                        (Finset.card_image_of_injOn hf_inj).symm
                  _ ≤ #(D2.filter fun p ↦ W ≤ p 0 + p 1) := Finset.card_le_card hf_sub
            have hRq_split : #(R_q.filter fun p ↦ W ≤ p 0 + p 1) =
                #(D1.filter fun p ↦ W ≤ p 0 + p 1) +
                  #((R_q ∩ R).filter fun p ↦ W ≤ p 0 + p 1) := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1
                ext p
                simp only [D1, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
                  Finset.mem_inter]
                tauto
              · exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2
                    (Finset.mem_inter.mp (Finset.mem_filter.mp hp2).1).2
            have hR_split_W : #(R.filter fun p ↦ W ≤ p 0 + p 1) =
                #(D2.filter fun p ↦ W ≤ p 0 + p 1) +
                  #((R_q ∩ R).filter fun p ↦ W ≤ p 0 + p 1) := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1
                ext p
                simp only [D2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
                  Finset.mem_inter]
                tauto
              · exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2
                    (Finset.mem_inter.mp (Finset.mem_filter.mp hp2).1).1
            change #(R.filter fun p ↦ W ≤ p 0 + p 1) ≥ _
            change #(R_q.filter fun p ↦ W ≤ p 0 + p 1) ≥ _ at hih_q
            omega

end MonomialFootprint

end Papers.arxiv_2305_05157
