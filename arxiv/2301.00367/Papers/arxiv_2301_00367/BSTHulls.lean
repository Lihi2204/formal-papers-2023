module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00367.ExternalNumbers
public import Papers.arxiv_2301_00367.Subuniverses
public import Papers.arxiv_2301_00367.UniformHulls

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# `BST` Standardization Construction of Nonstandard Hulls and External Numbers (Section 4)

This module formalizes Subsections 4.1, 4.2, 4.3, 4.4, and 4.7 of Hrbacek and Katz
(`arXiv:2301.00367`) directly inside a `BST` extension `e : ZFSet.{u} ↪ₑ[Language.set] M` using
Standardization (`stdSep`), `evalAt`, `IsWStandard`, `IsGoodW`, `IsKappaPlusGoodW`, and
`quotientW`, and proves canonical isometric / uniform / algebraic equivalences with the
ultrapower constructions of `MetricHulls.lean`, `UniformHulls.lean`, and `ExternalNumbers.lean`:

1. **Metric nonstandard hulls in `BST` (Subsections 4.1–4.2)**:
   - `bstMetricFiniteSet` ($B_w = {}^{\st}\{f \in A^I \mid f(w) \text{ finite}\}$ via `stdSep`),
     `BSTMetricNonstandardHull` ($\widehat{M}_w = B_w / E_w$), `bstMetricHullEmbed`, and
     `bstMetricHullEquiv` ($\simeqᵢ$ with `MetricNonstandardHull (bstUltrafilter e I w hw) A`).
   - `completeSpace_bstMetricNonstandardHull` (Theorem 4.7 under `IsGoodW e w`).
   - `bstRatNonstandardHullEquiv` (Example 4.1), `bstNatDiscreteHullEquiv` (Example 4.2),
     `BSTIsApproachable` (Example 4.3), `subuniverse_subset_exists_map` and
     `bstMetricHullEmbedOfSubuniverse` (Remark 4.6 for
     $\mathbb{S}_{w_1} \subseteq \mathbb{S}_{w_2}$).
2. **Uniform nonstandard hulls in `BST` (Subsection 4.3, Theorem 4.8)**:
   - `bstUniformFiniteSet`, `BSTUniformNonstandardHull`, `bstUniformHullEquiv`,
     `t2Space_bstUniformNonstandardHull`, `isUniformEmbedding_bstUniformHullEmbed`, and
     `completeSpace_bstUniformNonstandardHull` under `IsKappaPlusGoodW e I w hw (max #ι ℵ₀)`.
3. **Internal normed vector spaces in `BST` (Subsection 4.4)**:
   - `completeSpace_internalNormedHull_of_isGoodW`.
4. **Hyperreals and external numbers in `BST` (Subsection 4.7)**:
   - `realZF`, `realZFEquiv`, and `bstHyperrealEquiv` identifying `quotientW e I w realZF`
     ($\mathbb{R}^I / w$) with `Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ`
     (${}^*\mathbb{R}$), carrying both Minkowski addition and Minkowski multiplication on
     `ExternalNumber`.

## Source correspondence

- `main.tex` (`arXiv:2301.00367`, §4.1–4.4, §4.7, lines 649–989, 1186–1225).
-/

public section

namespace Papers.arxiv_2301_00367

open Cardinal Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure Metric Set
open scoped Uniformity

universe u v w

section BSTPairHelpers

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- Kuratowski pairing commutes with `evalAt`:
`⟨f(w), g(w)⟩ = (i ↦ ⟨f(i), g(i)⟩)(w)`. -/
theorem pairM_evalAt {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (f g : I → ZFSet.{u}) :
    pairM e (evalAt e I f w) (evalAt e I g w) =
      evalAt e I (fun i ↦ ZFSet.pair (f i) (g i)) w := by
  let F : ZFSet.{u} := zfFun I f
  let G : ZFSet.{u} := zfFun I g
  let P : ZFSet.{u} := zfFun I (fun i ↦ ZFSet.pair (f i) (g i))
  let φ : Language.set.Formula (Fin 4) :=
    ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
      (((pairMemSetFormula (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inr (1 : Fin 4)))
            (Term.var (Sum.inl 1)) ⊓
          pairMemSetFormula (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inr (2 : Fin 4)))
            (Term.var (Sum.inl 2)) ⊓
          pairMemSetFormula (Term.var (Sum.inr (0 : Fin 4))) (Term.var (Sum.inr (3 : Fin 4)))
            (Term.var (Sum.inl 3))).imp
        (isPairSetFormula (Term.var (Sum.inr (3 : Fin 4))) (Term.var (Sum.inr (1 : Fin 4)))
          (Term.var (Sum.inr (2 : Fin 4))))).all.all.all)).all
  have hzf : φ.Realize ![I, F, G, P] := by
    simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_inf, Term.realize_bdMem, realize_pairMemSetFormula_zfSet,
      realize_isPairSetFormula, isPairM_zfSet_iff, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, ZFSet.relMap_memSymb]
    intro a ha u v p ⟨⟨hu, hv⟩, hp⟩
    have hu' : ZFSet.pair a u ∈ F := by simpa [Fin.snoc] using hu
    have hv' : ZFSet.pair a v ∈ G := by simpa [Fin.snoc] using hv
    have hp' : ZFSet.pair a p ∈ P := by simpa [Fin.snoc] using hp
    obtain ⟨_, rfl⟩ := pair_mem_zfFun_iff.mp hu'
    obtain ⟨_, rfl⟩ := pair_mem_zfFun_iff.mp hv'
    obtain ⟨_, rfl⟩ := pair_mem_zfFun_iff.mp hp'
    rfl
  have hM := (e.map_formula φ ![I, F, G, P]).mpr hzf
  simp only [Formula.Realize, φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, Term.realize_bdMem, realize_pairMemSetFormula e,
    realize_isPairSetFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply] at hM
  have hp := hM w (by simpa [Fin.snoc] using memM_iff.mp hw)
    (evalAt e I f w) (evalAt e I g w) (evalAt e I (fun i ↦ ZFSet.pair (f i) (g i)) w)
    ⟨⟨by simpa [Fin.snoc] using pairMemM_evalAt e f hw,
      by simpa [Fin.snoc] using pairMemM_evalAt e g hw⟩,
     by simpa [Fin.snoc] using pairMemM_evalAt e (fun i ↦ ZFSet.pair (f i) (g i)) hw⟩
  exact (eq_pairM_of_isPairM e (by simpa [Fin.snoc] using hp)).symm

/-- Pair membership `⟨f(w), e b⟩ ∈_M e S` reduces to `U_w`-almost-everywhere membership
`⟨f i, b⟩ ∈ S`. -/
theorem pairMemM_evalAt_e_std_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (f : I → ZFSet.{u}) (b S : ZFSet.{u}) :
    pairMemM e (evalAt e I f w) (e b) (e S) ↔
      ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), ZFSet.pair (f i) b ∈ S := by
  rw [pairMemM_def, ← evalAt_const e b hw, pairM_evalAt e hw f (fun _ ↦ b),
    evalAt_mem_std_iff e _ S hw]
  have hsep : (I.sep fun a ↦ ∃ ha : a ∈ I, ZFSet.pair (f ⟨a, ha⟩) b ∈ S) =
      sepOfSet I { i : I | ZFSet.pair (f i) b ∈ S } := by
    ext a
    simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ha, h⟩ ↦ ⟨ha, ha, h⟩⟩
  rw [hsep, ← mem_bstUltrafilter_iff e hw]
  rfl

/-- Pair membership `⟨f(w), g(w)⟩ ∈_M e S` reduces to `U_w`-almost-everywhere membership
`⟨f i, g i⟩ ∈ S`. -/
theorem pairMemM_evalAt_evalAt_std_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (f g : I → ZFSet.{u}) (S : ZFSet.{u}) :
    pairMemM e (evalAt e I f w) (evalAt e I g w) (e S) ↔
      ∀ᶠ i in (bstUltrafilter e I w hw : Filter I), ZFSet.pair (f i) (g i) ∈ S := by
  rw [pairMemM_def, pairM_evalAt e hw f g, evalAt_mem_std_iff e _ S hw]
  have hsep : (I.sep fun a ↦ ∃ ha : a ∈ I, ZFSet.pair (f ⟨a, ha⟩) (g ⟨a, ha⟩) ∈ S) =
      sepOfSet I { i : I | ZFSet.pair (f i) (g i) ∈ S } := by
    ext a
    simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ha, h⟩ ↦ ⟨ha, ha, h⟩⟩
  rw [hsep, ← mem_bstUltrafilter_iff e hw]
  rfl

/-- Subuniverse inclusion $\mathbb{S}_{w_1} \subseteq \mathbb{S}_{w_2}$ induces a standard
function `h : I₂ → I₁` with `h(w₂) = w₁` pushing `bstUltrafilter e I₂ w₂ hw₂` forward to
`bstUltrafilter e I₁ w₁ hw₁`. -/
theorem subuniverse_subset_exists_map {I₁ I₂ : ZFSet.{u}} {w₁ w₂ : M}
    (hw₁ : memM w₁ (e I₁)) (hw₂ : memM w₂ (e I₂))
    (hsub : ∀ x : M, IsWStandard e w₁ x → IsWStandard e w₂ x) :
    ∃ h : I₂ → I₁,
      evalAt e I₂ (fun j ↦ (h j).1) w₂ = w₁ ∧
        bstUltrafilter e I₁ w₁ hw₁ = (bstUltrafilter e I₂ w₂ hw₂).map h := by
  have hw₁_std2 : IsWStandard e w₂ w₁ := hsub w₁ (isWStandard_self e hw₁)
  obtain ⟨f, hf⟩ := (isWStandard_iff_of_mem e hw₂).mp hw₁_std2
  have hI₁_ne : I₁.Nonempty := by
    let ψ : Language.set.Formula (Fin 1) :=
      ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl 0))).ex
    have hM : ψ.Realize ![e I₁] := by
      simp only [Formula.Realize, ψ, BoundedFormula.realize_ex, Term.realize_bdMem,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      exact ⟨w₁, memM_iff.mp hw₁⟩
    have hcomp : (⇑e ∘ ![I₁]) = ![e I₁] := by
      ext k
      fin_cases k
      rfl
    have hzf := (e.map_formula ψ ![I₁]).mp (by rw [hcomp]; exact hM)
    simp only [Formula.Realize, ψ, BoundedFormula.realize_ex, Term.realize_bdMem,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, ZFSet.relMap_memSymb] at hzf
    exact hzf
  obtain ⟨i₀, hi₀⟩ := hI₁_ne
  classical
  let h : I₂ → I₁ := fun j ↦ if hj : f j ∈ I₁ then ⟨f j, hj⟩ else ⟨i₀, hi₀⟩
  have hmem_S : ∀ᶠ j in (bstUltrafilter e I₂ w₂ hw₂ : Filter I₂), f j ∈ I₁ := by
    have h1 : memM (evalAt e I₂ f w₂) (e I₁) := hf ▸ hw₁
    rw [evalAt_mem_std_iff e f I₁ hw₂] at h1
    have hsep : (I₂.sep fun a ↦ ∃ ha : a ∈ I₂, f ⟨a, ha⟩ ∈ I₁) =
        sepOfSet I₂ { j : I₂ | f j ∈ I₁ } := by
      ext a
      simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ha, h⟩ ↦ ⟨ha, ha, h⟩⟩
    rw [hsep, ← mem_bstUltrafilter_iff e hw₂] at h1
    exact h1
  have heval : evalAt e I₂ (fun j ↦ (h j).1) w₂ = w₁ := by
    rw [← hf, evalAt_eq_iff e _ _ hw₂]
    have hsep : (I₂.sep fun a ↦ ∃ ha : a ∈ I₂, (h ⟨a, ha⟩).1 = f ⟨a, ha⟩) =
        sepOfSet I₂ { j : I₂ | (h j).1 = f j } := by
      ext a
      simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ha, h⟩ ↦ ⟨ha, ha, h⟩⟩
    rw [hsep, ← mem_bstUltrafilter_iff e hw₂]
    exact hmem_S.mono fun j hj ↦ by simp [h, hj]
  refine ⟨h, heval, ?_⟩
  ext S
  rw [Ultrafilter.mem_map, mem_bstUltrafilter_iff, mem_bstUltrafilter_iff, ← heval,
    evalAt_mem_std_iff e (fun j ↦ (h j).1) (sepOfSet I₁ S) hw₂]
  have hsep : (I₂.sep fun a ↦ ∃ ha : a ∈ I₂, (h ⟨a, ha⟩).1 ∈ sepOfSet I₁ S) =
      sepOfSet I₂ (h ⁻¹' S) := by
    ext a
    simp only [ZFSet.mem_sep, mem_sepOfSet_iff, Set.mem_preimage]
    constructor
    · rintro ⟨ha, _, ha', hmem⟩
      exact ⟨ha, hmem⟩
    · rintro ⟨ha, hmem⟩
      exact ⟨ha, ha, (h ⟨a, ha⟩).2, hmem⟩
  rw [hsep, ← mem_bstUltrafilter_iff e hw₂]

end BSTPairHelpers

/-! ### Subsections 4.1–4.2: Metric Nonstandard Hulls in `BST` -/

section BSTMetricHull

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- Standard `n`-ball relation `{(x, y) ∈ A × A | dist x y < n}` in `ZFSet.{u}`. -/
noncomputable def metricBallRelZF (A : ZFSet.{u}) [MetricSpace A] (n : ℕ) : ZFSet.{u} :=
  (ZFSet.prod A A).sep fun p ↦
    ∃ x y : A, p = ZFSet.pair x.1 y.1 ∧ dist x y < (n : ℝ)

@[simp]
lemma pair_mem_metricBallRelZF_iff {A : ZFSet.{u}} [MetricSpace A] {n : ℕ} {x y : A} :
    ZFSet.pair x.1 y.1 ∈ metricBallRelZF A n ↔ dist x y < (n : ℝ) := by
  simp only [metricBallRelZF, ZFSet.mem_sep, ZFSet.pair_mem_prod, x.2, y.2, and_self, true_and]
  constructor
  · rintro ⟨x', y', hpair, hdist⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hpair
    have hx' : x' = x := Subtype.ext hx.symm
    have hy' : y' = y := Subtype.ext hy.symm
    simpa [hx', hy'] using hdist
  · intro hdist
    exact ⟨x, y, rfl, hdist⟩

/-- **Standardization of $B_w$ (Subsection 4.1)**:
$B_w = {}^{\st}\{ f \in A^I \mid f(w) \text{ is finite in } A \}$. -/
noncomputable def bstMetricFiniteSet (I : ZFSet.{u}) (w : M)
    (A : ZFSet.{u}) [MetricSpace A] : ZFSet.{u} :=
  stdSep e (ZFSet.funs I A) fun g ↦
    ∃ p : A, ∃ n : ℕ, pairMemM e (appM e g w) (e p.1) (e (metricBallRelZF A n))

@[simp]
lemma zfFun_mem_bstMetricFiniteSet_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} [MetricSpace A] (f : I → A) :
    zfFun I (fun i ↦ (f i).1) ∈ bstMetricFiniteSet e I w A ↔
      IsFinitePoint (bstUltrafilter e I w hw) f := by
  have hmem_funs : zfFun I (fun i ↦ (f i).1) ∈ ZFSet.funs I A :=
    zfFunEquiv_apply I A f ▸ (zfFunEquiv I A f).2
  simp only [bstMetricFiniteSet, mem_stdSep_iff, hmem_funs, true_and]
  rw [isFinitePoint_iff]
  refine exists_congr fun p ↦ exists_congr fun n ↦ ?_
  rw [← evalAt_def e I (fun i ↦ (f i).1) w,
    pairMemM_evalAt_e_std_iff e hw (fun i ↦ (f i).1) p.1 (metricBallRelZF A n)]
  simp only [pair_mem_metricBallRelZF_iff]

/-- Canonical equivalence between the standardized `BST` set `bstMetricFiniteSet e I w A` and
`FiniteSeq (bstUltrafilter e I w hw) A`. -/
noncomputable def bstMetricFiniteEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] :
    ↥(bstMetricFiniteSet e I w A) ≃ FiniteSeq (bstUltrafilter e I w hw) A where
  toFun g :=
    let hg := (mem_stdSep_iff e).mp g.2
    let f := (zfFunEquiv I A).symm ⟨g.1, hg.1⟩
    ⟨f, (zfFun_mem_bstMetricFiniteSet_iff e hw f).mp (by
      have hg2 := g.2
      rwa [← zfFun_zfFunEquiv_symm I A ⟨g.1, hg.1⟩] at hg2)⟩
  invFun f :=
    ⟨zfFun I (fun i ↦ (f.1 i).1), (zfFun_mem_bstMetricFiniteSet_iff e hw f.1).mpr f.2⟩
  left_inv g := by
    apply Subtype.ext
    have hg := (mem_stdSep_iff e).mp g.2
    exact zfFun_zfFunEquiv_symm I A ⟨g.1, hg.1⟩
  right_inv f := by
    apply Subtype.ext
    apply (zfFunEquiv I A).injective
    apply Subtype.ext
    rw [zfFunEquiv_apply, zfFun_zfFunEquiv_symm]
    exact (zfFunEquiv_apply I A f.1).symm

/-- Equivalence relation $E_w$ on `bstMetricFiniteSet e I w A`: `d(f(w), g(w)) ≃ 0`. -/
def bstMetricHullRel (I : ZFSet.{u}) (w : M) (A : ZFSet.{u}) [MetricSpace A]
    (g₁ g₂ : ↥(bstMetricFiniteSet e I w A)) : Prop :=
  ∀ n : ℕ, 0 < n →
    pairMemM e (appM e (e g₁.1) w) (appM e (e g₂.1) w) (e (metricEntourageZF A n))

/-- **Standardization of $E_w$ (Subsection 4.1)**:
$E_w = {}^{\st}\{ \langle f, g \rangle \in B_w \times B_w \mid d(f(w), g(w)) \simeq 0 \}$. -/
noncomputable def bstMetricHullRelZF (I : ZFSet.{u}) (w : M)
    (A : ZFSet.{u}) [MetricSpace A] : ZFSet.{u} :=
  stdSep e (ZFSet.prod (bstMetricFiniteSet e I w A) (bstMetricFiniteSet e I w A)) fun p ↦
    ∃ g₁ g₂ : ↥(bstMetricFiniteSet e I w A),
      p = pairM e (e g₁.1) (e g₂.1) ∧ bstMetricHullRel e I w A g₁ g₂

/-- Definitional unfolding of `bstMetricHullRelZF`. -/
theorem bstMetricHullRelZF_def (I : ZFSet.{u}) (w : M) (A : ZFSet.{u}) [MetricSpace A] :
    bstMetricHullRelZF e I w A =
      stdSep e (ZFSet.prod (bstMetricFiniteSet e I w A) (bstMetricFiniteSet e I w A))
        fun p ↦ ∃ g₁ g₂ : ↥(bstMetricFiniteSet e I w A),
          p = pairM e (e g₁.1) (e g₂.1) ∧ bstMetricHullRel e I w A g₁ g₂ := by
  rfl

/-- Ordered-pair membership characterization for `bstMetricHullRelZF`. -/
theorem pair_mem_bstMetricHullRelZF_iff {I : ZFSet.{u}} {w : M} {A : ZFSet.{u}} [MetricSpace A]
    (g₁ g₂ : ↥(bstMetricFiniteSet e I w A)) :
    ZFSet.pair g₁.1 g₂.1 ∈ bstMetricHullRelZF e I w A ↔ bstMetricHullRel e I w A g₁ g₂ := by
  rw [bstMetricHullRelZF, mem_stdSep_iff]
  simp only [ZFSet.pair_mem_prod, g₁.2, g₂.2, and_self, true_and, e_pair]
  constructor
  · rintro ⟨g₁', g₂', hpair, hrel⟩
    obtain ⟨h1, h2⟩ := pairM_inj e hpair
    have hg1 : g₁' = g₁ := Subtype.ext (e.injective h1.symm)
    have hg2 : g₂' = g₂ := Subtype.ext (e.injective h2.symm)
    simpa [hg1, hg2] using hrel
  · intro hrel
    exact ⟨g₁, g₂, rfl, hrel⟩

lemma bstMetricHullRel_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} [MetricSpace A] (g₁ g₂ : ↥(bstMetricFiniteSet e I w A)) :
    bstMetricHullRel e I w A g₁ g₂ ↔
      metricHullRel (bstUltrafilter e I w hw)
        (bstMetricFiniteEquiv e hw A g₁) (bstMetricFiniteEquiv e hw A g₂) := by
  rw [bstMetricHullRel, metricHullRel_def]
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  have hg₁ : g₁.1 = zfFun I (fun i ↦ ((bstMetricFiniteEquiv e hw A g₁).1 i).1) :=
    (zfFun_zfFunEquiv_symm I A ⟨g₁.1, ((mem_stdSep_iff e).mp g₁.2).1⟩).symm
  have hg₂ : g₂.1 = zfFun I (fun i ↦ ((bstMetricFiniteEquiv e hw A g₂).1 i).1) :=
    (zfFun_zfFunEquiv_symm I A ⟨g₂.1, ((mem_stdSep_iff e).mp g₂.2).1⟩).symm
  conv_lhs => rw [hg₁, hg₂]
  rw [← evalAt_def e I _ w, ← evalAt_def e I _ w, pairMemM_evalAt_evalAt_std_iff e hw]
  simp only [pair_mem_metricEntourageZF_iff]

/-- Setoid $(B_w, E_w)$ for the `BST`-standardized metric nonstandard hull. -/
def bstMetricHullSetoid {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] : Setoid ↥(bstMetricFiniteSet e I w A) where
  r := bstMetricHullRel e I w A
  iseqv :=
    { refl := fun g ↦ (bstMetricHullRel_iff e hw g g).mpr
        ((equivalence_metricHullRel (bstUltrafilter e I w hw)).refl _)
      symm := fun h ↦ (bstMetricHullRel_iff e hw _ _).mpr
        ((equivalence_metricHullRel (bstUltrafilter e I w hw)).symm
          ((bstMetricHullRel_iff e hw _ _).mp h))
      trans := fun h₁ h₂ ↦ (bstMetricHullRel_iff e hw _ _).mpr
        ((equivalence_metricHullRel (bstUltrafilter e I w hw)).trans
          ((bstMetricHullRel_iff e hw _ _).mp h₁)
          ((bstMetricHullRel_iff e hw _ _).mp h₂)) }

/-- **Metric Nonstandard Hull in `BST` (Subsection 4.1)**: $\widehat{M}_w = B_w / E_w$. -/
@[expose] def BSTMetricNonstandardHull {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] : Type (u + 1) :=
  Quotient (bstMetricHullSetoid e hw A)

/-- Standard-part pre-distance $D_w(f, g) = \mathrm{sh}(d(f(w), g(w)))$ on
`bstMetricFiniteSet e I w A`. -/
noncomputable def bstMetricHullPreDist {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} [MetricSpace A] (g₁ g₂ : ↥(bstMetricFiniteSet e I w A)) : ℝ :=
  metricHullPreDist (bstUltrafilter e I w hw)
    (bstMetricFiniteEquiv e hw A g₁) (bstMetricFiniteEquiv e hw A g₂)

lemma bstMetricHullPreDist_respects {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} [MetricSpace A] {g₁ g₁' g₂ g₂' : ↥(bstMetricFiniteSet e I w A)}
    (h₁ : (bstMetricHullSetoid e hw A).r g₁ g₁')
    (h₂ : (bstMetricHullSetoid e hw A).r g₂ g₂') :
    bstMetricHullPreDist e hw g₁ g₂ = bstMetricHullPreDist e hw g₁' g₂' := by
  let U := bstUltrafilter e I w hw
  have ha0 : metricHullPreDist U (bstMetricFiniteEquiv e hw A g₁)
      (bstMetricFiniteEquiv e hw A g₁') = 0 :=
    (metricHullRel_iff_preDist_eq_zero U).mp ((bstMetricHullRel_iff e hw _ _).mp h₁)
  have hb0 : metricHullPreDist U (bstMetricFiniteEquiv e hw A g₂)
      (bstMetricFiniteEquiv e hw A g₂') = 0 :=
    (metricHullRel_iff_preDist_eq_zero U).mp ((bstMetricHullRel_iff e hw _ _).mp h₂)
  have h1 : bstMetricHullPreDist e hw g₁ g₂ ≤ bstMetricHullPreDist e hw g₁' g₂' := by
    calc bstMetricHullPreDist e hw g₁ g₂
        ≤ metricHullPreDist U (bstMetricFiniteEquiv e hw A g₁)
            (bstMetricFiniteEquiv e hw A g₁') +
          metricHullPreDist U (bstMetricFiniteEquiv e hw A g₁')
            (bstMetricFiniteEquiv e hw A g₂) := metricHullPreDist_triangle U _ _ _
      _ ≤ 0 + (bstMetricHullPreDist e hw g₁' g₂' +
            metricHullPreDist U (bstMetricFiniteEquiv e hw A g₂')
              (bstMetricFiniteEquiv e hw A g₂)) := by
          gcongr
          · exact ha0.le
          · exact metricHullPreDist_triangle U _ _ _
      _ = bstMetricHullPreDist e hw g₁' g₂' := by
          rw [metricHullPreDist_comm U (bstMetricFiniteEquiv e hw A g₂') _, hb0, add_zero, zero_add]
  have h2 : bstMetricHullPreDist e hw g₁' g₂' ≤ bstMetricHullPreDist e hw g₁ g₂ := by
    calc bstMetricHullPreDist e hw g₁' g₂'
        ≤ metricHullPreDist U (bstMetricFiniteEquiv e hw A g₁')
            (bstMetricFiniteEquiv e hw A g₁) +
          metricHullPreDist U (bstMetricFiniteEquiv e hw A g₁)
            (bstMetricFiniteEquiv e hw A g₂') := metricHullPreDist_triangle U _ _ _
      _ ≤ 0 + (bstMetricHullPreDist e hw g₁ g₂ +
            metricHullPreDist U (bstMetricFiniteEquiv e hw A g₂)
              (bstMetricFiniteEquiv e hw A g₂')) := by
          gcongr
          · rw [metricHullPreDist_comm, ha0]
          · exact metricHullPreDist_triangle U _ _ _
      _ = bstMetricHullPreDist e hw g₁ g₂ := by rw [hb0, add_zero, zero_add]
  exact le_antisymm h1 h2

@[elab_as_elim]
private lemma metricNonstandardHull_ind {I : Type u} {U : Ultrafilter I} {X : Type v}
    [MetricSpace X] {P : MetricNonstandardHull U X → Prop}
    (h : ∀ f : FiniteSeq U X, P (metricHullMk U f)) (x : MetricNonstandardHull U X) : P x :=
  Quotient.inductionOn x fun f ↦ (metricHullMk_def U f) ▸ h f

lemma bstMetricHullSetoid_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (g₁ g₂ : ↥(bstMetricFiniteSet e I w A)) :
    (bstMetricHullSetoid e hw A).r g₁ g₂ ↔ bstMetricHullRel e I w A g₁ g₂ := Iff.rfl

noncomputable instance instMetricSpaceBSTMetricNonstandardHull
    {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (A : ZFSet.{u}) [MetricSpace A] :
    MetricSpace (BSTMetricNonstandardHull e hw A) where
  dist := Quotient.lift₂ (bstMetricHullPreDist e hw) fun _ _ _ _ h₁ h₂ ↦
    bstMetricHullPreDist_respects e hw h₁ h₂
  dist_self x := Quotient.inductionOn x fun g ↦ by
    change bstMetricHullPreDist e hw g g = 0
    exact metricHullPreDist_self _ _
  dist_comm x y := Quotient.inductionOn₂ x y fun g₁ g₂ ↦ by
    change bstMetricHullPreDist e hw g₁ g₂ = bstMetricHullPreDist e hw g₂ g₁
    exact metricHullPreDist_comm _ _ _
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun g₁ g₂ g₃ ↦ by
    change bstMetricHullPreDist e hw g₁ g₃ ≤
      bstMetricHullPreDist e hw g₁ g₂ + bstMetricHullPreDist e hw g₂ g₃
    exact metricHullPreDist_triangle _ _ _ _
  eq_of_dist_eq_zero {x y} h := Quotient.inductionOn₂ x y (fun g₁ g₂ h₀ ↦
    Quotient.sound ((bstMetricHullSetoid_iff e hw A g₁ g₂).mpr
      ((bstMetricHullRel_iff e hw g₁ g₂).mpr
        ((metricHullRel_iff_preDist_eq_zero (bstUltrafilter e I w hw)).mpr (by
          change bstMetricHullPreDist e hw g₁ g₂ = 0 at h₀
          exact h₀))))) h

/-- Canonical isometric embedding $c : A \to \widehat{M}_w$ via constant standard functions. -/
noncomputable def bstMetricHullEmbed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (a : A) : BSTMetricNonstandardHull e hw A :=
  Quotient.mk (bstMetricHullSetoid e hw A)
    ((bstMetricFiniteEquiv e hw A).symm (FiniteSeq.const (bstUltrafilter e I w hw) a))

private noncomputable def bstMetricHullToFun {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] :
    BSTMetricNonstandardHull e hw A → MetricNonstandardHull (bstUltrafilter e I w hw) A :=
  Quotient.lift
    (fun g ↦ metricHullMk (bstUltrafilter e I w hw) (bstMetricFiniteEquiv e hw A g))
    fun g₁ g₂ h ↦ eq_of_dist_eq_zero ((dist_metricNonstandardHull_mk _ _ _).trans
      ((metricHullRel_iff_preDist_eq_zero _).mp ((bstMetricHullRel_iff e hw g₁ g₂).mp h)))

private lemma bstMetricHullToFun_mk {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (g : ↥(bstMetricFiniteSet e I w A)) :
    bstMetricHullToFun e hw A (Quotient.mk (bstMetricHullSetoid e hw A) g) =
      metricHullMk (bstUltrafilter e I w hw) (bstMetricFiniteEquiv e hw A g) := rfl

private noncomputable def bstMetricHullInvFun {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] :
    MetricNonstandardHull (bstUltrafilter e I w hw) A → BSTMetricNonstandardHull e hw A :=
  Quotient.lift
    (fun f ↦ Quotient.mk (bstMetricHullSetoid e hw A) ((bstMetricFiniteEquiv e hw A).symm f))
    fun f₁ f₂ h ↦ Quotient.sound (by
      change bstMetricHullRel e I w A _ _
      rw [bstMetricHullRel_iff e hw]
      have hmk : metricHullMk (bstUltrafilter e I w hw) f₁ =
          metricHullMk (bstUltrafilter e I w hw) f₂ := by
        rw [metricHullMk_def, metricHullMk_def]
        exact Quotient.sound h
      have hpre : metricHullPreDist (bstUltrafilter e I w hw) f₁ f₂ = 0 :=
        (dist_metricNonstandardHull_mk (bstUltrafilter e I w hw) f₁ f₂).symm.trans
          (by rw [hmk, dist_self])
      have hrel := (metricHullRel_iff_preDist_eq_zero (bstUltrafilter e I w hw)).mpr hpre
      simpa only [Equiv.apply_symm_apply] using hrel)

private lemma bstMetricHullInvFun_mk {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (f : FiniteSeq (bstUltrafilter e I w hw) A) :
    bstMetricHullInvFun e hw A (metricHullMk (bstUltrafilter e I w hw) f) =
      Quotient.mk (bstMetricHullSetoid e hw A) ((bstMetricFiniteEquiv e hw A).symm f) := by
  rw [metricHullMk_def]
  rfl

/-- Canonical isometric equivalence between `BSTMetricNonstandardHull e hw A` and
`MetricNonstandardHull (bstUltrafilter e I w hw) A`. -/
noncomputable def bstMetricHullEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] :
    BSTMetricNonstandardHull e hw A ≃ᵢ MetricNonstandardHull (bstUltrafilter e I w hw) A :=
  IsometryEquiv.mk' (bstMetricHullToFun e hw A) (bstMetricHullInvFun e hw A)
    (fun y ↦ by
      induction y using metricNonstandardHull_ind with | h f =>
      exact eq_of_dist_eq_zero (by
        rw [bstMetricHullInvFun_mk, bstMetricHullToFun_mk, Equiv.apply_symm_apply,
          dist_metricNonstandardHull_mk, metricHullPreDist_self]))
    (Isometry.of_dist_eq fun x y ↦ Quotient.inductionOn₂ x y fun g₁ g₂ ↦ by
      change dist (bstMetricHullToFun e hw A (Quotient.mk (bstMetricHullSetoid e hw A) g₁))
        (bstMetricHullToFun e hw A (Quotient.mk (bstMetricHullSetoid e hw A) g₂)) =
        bstMetricHullPreDist e hw g₁ g₂
      rw [bstMetricHullToFun_mk, bstMetricHullToFun_mk, dist_metricNonstandardHull_mk]
      rfl)

@[simp]
theorem bstMetricHullEquiv_embed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (a : A) :
    bstMetricHullEquiv e hw A (bstMetricHullEmbed e hw A a) =
      metricHullEmbed (bstUltrafilter e I w hw) A a := by
  change bstMetricHullToFun e hw A (Quotient.mk (bstMetricHullSetoid e hw A)
    ((bstMetricFiniteEquiv e hw A).symm (FiniteSeq.const (bstUltrafilter e I w hw) a))) =
    metricHullEmbed (bstUltrafilter e I w hw) A a
  rw [bstMetricHullToFun_mk, Equiv.apply_symm_apply, metricHullEmbed_apply]

theorem isometry_bstMetricHullEmbed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] : Isometry (bstMetricHullEmbed e hw A) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [← (bstMetricHullEquiv e hw A).dist_eq, bstMetricHullEquiv_embed, bstMetricHullEquiv_embed]
    exact (isometry_metricHullEmbed (bstUltrafilter e I w hw) (X := A)).dist_eq x y

/-- **Theorem 4.7 (`nshull`, `BST` formulation)**: If `w ∈_M e I` is good (`IsGoodW e w`), then
the `BST`-standardized metric nonstandard hull `BSTMetricNonstandardHull e hw A` is complete. -/
theorem completeSpace_bstMetricNonstandardHull {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (A : ZFSet.{u}) [MetricSpace A] :
    CompleteSpace (BSTMetricNonstandardHull e hw A) := by
  have hU : (bstUltrafilter e I w hw : Filter I).IsCountablyIncomplete :=
    (isGoodW_iff_isCountablyIncomplete e hw).mp hgood
  have : CompleteSpace (MetricNonstandardHull (bstUltrafilter e I w hw) A) :=
    completeSpace_metricNonstandardHull hU
  exact (bstMetricHullEquiv e hw A).completeSpace_iff.mpr inferInstance

private lemma mem_omega_iff_nat' {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, x = (n : Ordinal.{u}).toZFSet := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.lt_omega0.mpr ⟨n, rfl⟩, rfl⟩

/-- Canonical bijection `↥ZFSet.omega.{u} ≃ ℕ`. -/
noncomputable def zfOmegaEquivNat : ↥ZFSet.omega.{u} ≃ ℕ where
  toFun x := Classical.choose (p := fun n : ℕ ↦ x.1 = (n : Ordinal.{u}).toZFSet)
    (mem_omega_iff_nat'.mp x.2)
  invFun n := ⟨(n : Ordinal.{u}).toZFSet, mem_omega_iff_nat'.mpr ⟨n, rfl⟩⟩
  left_inv x := Subtype.ext (Classical.choose_spec
    (p := fun n : ℕ ↦ x.1 = (n : Ordinal.{u}).toZFSet) (mem_omega_iff_nat'.mp x.2)).symm
  right_inv n := by
    have hspec : (n : Ordinal.{u}).toZFSet =
        ((Classical.choose (p := fun k : ℕ ↦ (n : Ordinal.{u}).toZFSet = (k : Ordinal.{u}).toZFSet)
          ⟨n, rfl⟩ : ℕ) : Ordinal.{u}).toZFSet :=
      Classical.choose_spec
        (p := fun k : ℕ ↦ (n : Ordinal.{u}).toZFSet = (k : Ordinal.{u}).toZFSet) ⟨n, rfl⟩
    exact Nat.cast_injective (Ordinal.toZFSet_injective hspec.symm)

/-- Standard set `ratZF := ZFSet.omega.{u}` equipped with a bijection `ratZFEquiv : ↥ratZF ≃ ℚ`,
yielding a standard metric space structure on `ratZF` isometric to `ℚ`. -/
noncomputable def ratZFEquiv : ↥ZFSet.omega.{u} ≃ ℚ :=
  zfOmegaEquivNat.trans (Denumerable.eqv ℚ).symm

/-- Standard metric space structure on `ZFSet.omega.{u}` induced by
`ratZFEquiv : ↥ZFSet.omega ≃ ℚ`. -/
@[instance_reducible]
noncomputable def instMetricSpaceRatZF : MetricSpace ↥ZFSet.omega.{u} :=
  MetricSpace.induced ratZFEquiv ratZFEquiv.injective inferInstance

/-- Definitional unfolding of `instMetricSpaceRatZF`. -/
theorem instMetricSpaceRatZF_def :
    instMetricSpaceRatZF.{u} =
      MetricSpace.induced ratZFEquiv ratZFEquiv.injective inferInstance := by
  rfl

/-- Distance formula on `ZFSet.omega.{u}` under `instMetricSpaceRatZF`. -/
theorem instMetricSpaceRatZF_dist (x y : ↥ZFSet.omega.{u}) :
    @dist ↥ZFSet.omega.{u} instMetricSpaceRatZF.toDist x y =
      dist (ratZFEquiv x) (ratZFEquiv y) := by
  rfl

private noncomputable def ratZFToRatHullEquiv {I : Type v} (U : Ultrafilter I) :
    @MetricNonstandardHull I U ↥ZFSet.omega.{u} instMetricSpaceRatZF ≃ᵢ
      MetricNonstandardHull U ℚ := by
  let : MetricSpace ↥ZFSet.omega.{u} := instMetricSpaceRatZF
  let f : FiniteSeq U ↥ZFSet.omega.{u} → FiniteSeq U ℚ :=
    fun s ↦ ⟨fun i ↦ ratZFEquiv (s.1 i),
      let ⟨p, n, hp⟩ := (isFinitePoint_iff _ _).mp s.2
      (isFinitePoint_iff _ _).mpr ⟨ratZFEquiv p, n, hp⟩⟩
  let g : FiniteSeq U ℚ → FiniteSeq U ↥ZFSet.omega.{u} :=
    fun s ↦ ⟨fun i ↦ ratZFEquiv.symm (s.1 i),
      let ⟨p, n, hp⟩ := (isFinitePoint_iff _ _).mp s.2
      (isFinitePoint_iff _ _).mpr ⟨ratZFEquiv.symm p, n, by
        change ∀ᶠ i in _, dist (ratZFEquiv (ratZFEquiv.symm (s.1 i)))
          (ratZFEquiv (ratZFEquiv.symm p)) < (n : ℝ)
        simpa only [Equiv.apply_symm_apply] using hp⟩⟩
  have hdist_symm (x y : ℚ) :
      @dist ↥ZFSet.omega.{u} instMetricSpaceRatZF.toDist
        (ratZFEquiv.symm x) (ratZFEquiv.symm y) = dist x y := by
    change dist (ratZFEquiv (ratZFEquiv.symm x)) (ratZFEquiv (ratZFEquiv.symm y)) = dist x y
    simp
  let toFun : MetricNonstandardHull U ↥ZFSet.omega.{u} → MetricNonstandardHull U ℚ :=
    Quotient.lift (fun s ↦ metricHullMk _ (f s)) fun s₁ s₂ h ↦ eq_of_dist_eq_zero (by
      rw [dist_metricNonstandardHull_mk]
      have hmk : metricHullMk U s₁ = metricHullMk U s₂ := by
        rw [metricHullMk_def, metricHullMk_def]; exact Quotient.sound h
      have hpre : metricHullPreDist U s₁ s₂ = 0 :=
        (dist_metricNonstandardHull_mk _ s₁ s₂).symm.trans (by rw [hmk, dist_self])
      rw [metricHullPreDist_def] at hpre ⊢
      exact hpre)
  let invFun : MetricNonstandardHull U ℚ → MetricNonstandardHull U ↥ZFSet.omega.{u} :=
    Quotient.lift (fun s ↦ metricHullMk _ (g s)) fun s₁ s₂ h ↦ eq_of_dist_eq_zero (by
      rw [dist_metricNonstandardHull_mk]
      have hmk : metricHullMk U s₁ = metricHullMk U s₂ := by
        rw [metricHullMk_def, metricHullMk_def]; exact Quotient.sound h
      have hpre : metricHullPreDist U s₁ s₂ = 0 :=
        (dist_metricNonstandardHull_mk _ s₁ s₂).symm.trans (by rw [hmk, dist_self])
      rw [metricHullPreDist_def] at hpre ⊢
      simpa only [g, hdist_symm] using hpre)
  have hto_mk (s) : toFun (metricHullMk _ s) = metricHullMk _ (f s) := by
    dsimp [toFun]; rw [metricHullMk_def]; rfl
  have hinv_mk (s) : invFun (metricHullMk _ s) = metricHullMk _ (g s) := by
    dsimp [invFun]; rw [metricHullMk_def]; rfl
  exact IsometryEquiv.mk' toFun invFun
    (fun y ↦ by
      induction y using metricNonstandardHull_ind with | h s =>
      exact eq_of_dist_eq_zero (by
        rw [hinv_mk, hto_mk, dist_metricNonstandardHull_mk, metricHullPreDist_def]
        have heq : ((fun i ↦ dist ((f (g s)).1 i) (s.1 i)) :
            Filter.Germ (U : Filter I) ℝ) = 0 :=
          Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i ↦ by simp [f, g])
        rw [heq]
        exact U.st_const 0))
    (Isometry.of_dist_eq fun x y ↦ by
      induction x using metricNonstandardHull_ind with | h s₁ =>
      induction y using metricNonstandardHull_ind with | h s₂ =>
      rw [hto_mk, hto_mk, dist_metricNonstandardHull_mk, dist_metricNonstandardHull_mk,
        metricHullPreDist_def, metricHullPreDist_def]
      rfl)

private lemma ratZFToRatHullEquiv_embed {I : Type v} (U : Ultrafilter I) (q : ↥ZFSet.omega.{u}) :
    ratZFToRatHullEquiv U (@metricHullEmbed I U ↥ZFSet.omega.{u} instMetricSpaceRatZF q) =
      metricHullEmbed U ℚ (ratZFEquiv q) := by
  let : MetricSpace ↥ZFSet.omega.{u} := instMetricSpaceRatZF
  rw [metricHullEmbed_apply, metricHullEmbed_apply]
  apply eq_of_dist_eq_zero
  have hmk : ratZFToRatHullEquiv U (metricHullMk U (FiniteSeq.const U q)) =
      metricHullMk U
        ⟨fun i ↦ ratZFEquiv ((FiniteSeq.const U q).1 i),
          (isFinitePoint_iff _ _).mpr ⟨ratZFEquiv q, 1, Filter.Eventually.of_forall fun _ ↦ by
            simp⟩⟩ := by
    dsimp [ratZFToRatHullEquiv]; rw [metricHullMk_def]; rfl
  rw [hmk, dist_metricNonstandardHull_mk, metricHullPreDist_def]
  have heq : ((fun i ↦ dist (ratZFEquiv ((FiniteSeq.const U q).1 i))
      ((FiniteSeq.const U (ratZFEquiv q)).1 i)) : Filter.Germ (U : Filter I) ℝ) = 0 :=
    Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i ↦ by
      simp [FiniteSeq.const_coe])
  rw [heq]
  exact U.st_const 0

/-- **Example 4.1 (`exx1`, `BST` formulation)**: For good `w ∈_M e I`, the `BST` nonstandard hull
of `ℚ` (modeled on `ZFSet.omega` via `instMetricSpaceRatZF`) is isometrically equivalent to `ℝ`.
-/
noncomputable def bstRatNonstandardHullEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) :
    @BSTMetricNonstandardHull M _ e I w hw ZFSet.omega.{u} instMetricSpaceRatZF ≃ᵢ ℝ :=
  let : MetricSpace ↥ZFSet.omega.{u} := instMetricSpaceRatZF
  (bstMetricHullEquiv e hw ZFSet.omega.{u}).trans
    ((ratZFToRatHullEquiv (bstUltrafilter e I w hw)).trans
      (ratNonstandardHullEquiv (bstUltrafilter e I w hw)
        ((isGoodW_iff_isCountablyIncomplete e hw).mp hgood)))

/-- `bstRatNonstandardHullEquiv` restricts to `ratZFEquiv` on `bstMetricHullEmbed`. -/
theorem bstRatNonstandardHullEquiv_embed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (q : ↥ZFSet.omega.{u}) :
    bstRatNonstandardHullEquiv e hw hgood
        (@bstMetricHullEmbed M _ e I w hw ZFSet.omega.{u} instMetricSpaceRatZF q) =
      (ratZFEquiv q : ℝ) := by
  let : MetricSpace ↥ZFSet.omega.{u} := instMetricSpaceRatZF
  dsimp [bstRatNonstandardHullEquiv]
  rw [bstMetricHullEquiv_embed, ratZFToRatHullEquiv_embed, ratNonstandardHullEquiv_embed]

private lemma isFinitePoint_discrete' {I : Type u} (U : Ultrafilter I) {α : Type v}
    (f : I → BMetric.DiscreteMetric α) : IsFinitePoint U f := by
  have : Nonempty I := Filter.nonempty_of_neBot (U : Filter I)
  let i₀ : I := Classical.arbitrary I
  refine (isFinitePoint_iff U f).mpr ⟨f i₀, 2, Filter.Eventually.of_forall fun i ↦ ?_⟩
  have hle : dist (f i) (f i₀) ≤ 1 := by
    simp only [BMetric.dist_discreteMetric, BMetric.discreteDist]
    split_ifs <;> norm_num
  exact lt_of_le_of_lt hle (by norm_num)

/-- Discrete metric structure on `ZFSet.omega.{u}` induced by `BMetric.DiscreteMetric`. -/
@[instance_reducible]
noncomputable def instMetricSpaceOmegaDiscrete : MetricSpace ↥ZFSet.omega.{u} :=
  MetricSpace.induced BMetric.DiscreteMetric.toDiscrete
    BMetric.DiscreteMetric.toDiscrete.injective inferInstance

/-- Definitional unfolding of `instMetricSpaceOmegaDiscrete`. -/
theorem instMetricSpaceOmegaDiscrete_def :
    instMetricSpaceOmegaDiscrete.{u} =
      MetricSpace.induced BMetric.DiscreteMetric.toDiscrete
        BMetric.DiscreteMetric.toDiscrete.injective inferInstance := by
  rfl

/-- Distance formula on `ZFSet.omega.{u}` under `instMetricSpaceOmegaDiscrete`. -/
theorem instMetricSpaceOmegaDiscrete_dist (x y : ↥ZFSet.omega.{u}) :
    @dist ↥ZFSet.omega.{u} instMetricSpaceOmegaDiscrete.toDist x y =
      BMetric.discreteDist x y := by
  change dist (BMetric.DiscreteMetric.toDiscrete x) (BMetric.DiscreteMetric.toDiscrete y) = _
  rw [BMetric.dist_discreteMetric]
  rfl

/-- **Example 4.2 (`exx2`, `BST` formulation)**: Under the discrete metric on `ZFSet.omega.{u}`,
`BSTMetricNonstandardHull` is isometrically equivalent to
`DiscreteMetric (quotientW e I w ZFSet.omega)`. -/
noncomputable def bstNatDiscreteHullEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) :
    @IsometryEquiv
      (@BSTMetricNonstandardHull M _ e I w hw ZFSet.omega.{u} instMetricSpaceOmegaDiscrete)
      (BMetric.DiscreteMetric (quotientW e I w ZFSet.omega.{u}))
      (@instMetricSpaceBSTMetricNonstandardHull M _ e I w hw ZFSet.omega.{u}
        instMetricSpaceOmegaDiscrete).toPseudoEMetricSpace
      inferInstance := by
  let : MetricSpace ↥ZFSet.omega.{u} := instMetricSpaceOmegaDiscrete
  let e1 := bstMetricHullEquiv e hw ZFSet.omega.{u}
  let U := bstUltrafilter e I w hw
  let toFun : MetricNonstandardHull U ↥ZFSet.omega.{u} →
      MetricNonstandardHull U (BMetric.DiscreteMetric ↥ZFSet.omega.{u}) :=
    Quotient.lift (fun s ↦ metricHullMk _
      ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete (s.1 i), isFinitePoint_discrete' U _⟩)
      fun s₁ s₂ h ↦ eq_of_dist_eq_zero (by
        rw [dist_metricNonstandardHull_mk]
        have hmk : metricHullMk U s₁ = metricHullMk U s₂ := by
          rw [metricHullMk_def, metricHullMk_def]; exact Quotient.sound h
        have hpre := (dist_metricNonstandardHull_mk U s₁ s₂).symm.trans (by rw [hmk, dist_self])
        rw [metricHullPreDist_def] at hpre ⊢
        exact hpre)
  let invFun : MetricNonstandardHull U (BMetric.DiscreteMetric ↥ZFSet.omega.{u}) →
      MetricNonstandardHull U ↥ZFSet.omega.{u} :=
    Quotient.lift (fun s ↦ metricHullMk _
      ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (s.1 i),
        let ⟨p, n, hp⟩ := (isFinitePoint_iff _ _).mp s.2
        (isFinitePoint_iff _ _).mpr ⟨BMetric.DiscreteMetric.toDiscrete.symm p, n, hp⟩⟩)
      fun s₁ s₂ h ↦ eq_of_dist_eq_zero (by
        rw [dist_metricNonstandardHull_mk]
        have hmk : metricHullMk U s₁ = metricHullMk U s₂ := by
          rw [metricHullMk_def, metricHullMk_def]; exact Quotient.sound h
        have hpre := (dist_metricNonstandardHull_mk U s₁ s₂).symm.trans (by rw [hmk, dist_self])
        rw [metricHullPreDist_def] at hpre ⊢
        exact hpre)
  have hto_mk (s) : toFun (metricHullMk _ s) = metricHullMk _
      ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete (s.1 i), isFinitePoint_discrete' U _⟩ := by
    dsimp [toFun]; rw [metricHullMk_def]; rfl
  have hinv_mk (s) : invFun (metricHullMk _ s) = metricHullMk _
      ⟨fun i ↦ BMetric.DiscreteMetric.toDiscrete.symm (s.1 i),
        let ⟨p, n, hp⟩ := (isFinitePoint_iff _ _).mp s.2
        (isFinitePoint_iff _ _).mpr ⟨BMetric.DiscreteMetric.toDiscrete.symm p, n, hp⟩⟩ := by
    dsimp [invFun]; rw [metricHullMk_def]; rfl
  let e2 : MetricNonstandardHull U ↥ZFSet.omega.{u} ≃ᵢ
      MetricNonstandardHull U (BMetric.DiscreteMetric ↥ZFSet.omega.{u}) :=
    IsometryEquiv.mk' toFun invFun
      (fun y ↦ by
        induction y using metricNonstandardHull_ind with | h s =>
        exact eq_of_dist_eq_zero (by
          rw [hinv_mk, hto_mk, dist_metricNonstandardHull_mk, metricHullPreDist_def]
          have heq : ((fun i ↦ dist (BMetric.DiscreteMetric.toDiscrete
              (BMetric.DiscreteMetric.toDiscrete.symm (s.1 i))) (s.1 i)) :
              Filter.Germ (U : Filter I) ℝ) = 0 :=
            Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i ↦ by simp)
          rw [heq]
          exact U.st_const 0))
      (Isometry.of_dist_eq fun x y ↦ by
        induction x using metricNonstandardHull_ind with | h s₁ =>
        induction y using metricNonstandardHull_ind with | h s₂ =>
        rw [hto_mk, hto_mk, dist_metricNonstandardHull_mk, dist_metricNonstandardHull_mk,
          metricHullPreDist_def, metricHullPreDist_def]
        rfl)
  let e3 := discreteHullEquiv U ↥ZFSet.omega.{u}
  let e4 : BMetric.DiscreteMetric (Filter.Germ (U : Filter I) ↥ZFSet.omega.{u}) ≃ᵢ
      BMetric.DiscreteMetric (quotientW e I w ZFSet.omega.{u}) :=
    IsometryEquiv.mk'
      (fun x ↦ BMetric.DiscreteMetric.toDiscrete
        ((quotientWEquivUltrapower e hw ZFSet.omega.{u}).symm
          (BMetric.DiscreteMetric.toDiscrete.symm x)))
      (fun y ↦ BMetric.DiscreteMetric.toDiscrete
        (quotientWEquivUltrapower e hw ZFSet.omega.{u}
          (BMetric.DiscreteMetric.toDiscrete.symm y)))
      (fun y ↦ by simp)
      (Isometry.of_dist_eq fun x y ↦ by
        simp only [BMetric.dist_discreteMetric, BMetric.discreteDist]
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ((quotientWEquivUltrapower e hw ZFSet.omega.{u}).symm.injective
            (BMetric.DiscreteMetric.toDiscrete.symm.injective h1)))
        · exact False.elim (h1 (congrArg BMetric.DiscreteMetric.toDiscrete
            (congrArg (quotientWEquivUltrapower e hw ZFSet.omega.{u}).symm
              (congrArg BMetric.DiscreteMetric.toDiscrete.symm h2))))
        · rfl)
  exact e1.trans (e2.trans (e3.trans e4))

/-- **Example 4.3 (`exx3`, `BST` formulation)**: A finite sequence
`g : ↥(bstMetricFiniteSet e I w A)` is approachable iff its class lies in the closure of
`Set.range (bstMetricHullEmbed e hw A)`. -/
def BSTIsApproachable {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (g : ↥(bstMetricFiniteSet e I w A)) : Prop :=
  IsApproachable (bstUltrafilter e I w hw) (bstMetricFiniteEquiv e hw A g)

theorem bstIsApproachable_iff_mem_closure_range {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (A : ZFSet.{u}) [MetricSpace A] (g : ↥(bstMetricFiniteSet e I w A)) :
    BSTIsApproachable e hw A g ↔
      (Quotient.mk (bstMetricHullSetoid e hw A) g : BSTMetricNonstandardHull e hw A) ∈
        closure (Set.range (bstMetricHullEmbed e hw A)) := by
  rw [BSTIsApproachable, isApproachable_iff_mem_closure_range]
  have himg : Set.range (metricHullEmbed (bstUltrafilter e I w hw) A) =
      (bstMetricHullEquiv e hw A) '' Set.range (bstMetricHullEmbed e hw A) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, bstMetricHullEquiv_embed]
  have hcl := (bstMetricHullEquiv e hw A).toHomeomorph.isInducing.closure_eq_preimage_closure_image
    (s := Set.range (bstMetricHullEmbed e hw A))
  have hmem : (bstMetricHullEquiv e hw A)
      (Quotient.mk (bstMetricHullSetoid e hw A) g : BSTMetricNonstandardHull e hw A) =
      metricHullMk (bstUltrafilter e I w hw) (bstMetricFiniteEquiv e hw A g) := rfl
  rw [himg, ← hmem]
  exact (congrArg (_ ∈ ·) hcl).symm.to_iff

/-- **Remark 4.6 (`remark6`, `BST` formulation)**: Whenever
$\mathbb{S}_{w_1} \subseteq \mathbb{S}_{w_2}$, there is a canonical isometric embedding
`BSTMetricNonstandardHull e hw₁ A → BSTMetricNonstandardHull e hw₂ A`. -/
theorem bstMetricHullEmbedOfSubuniverse {I₁ I₂ : ZFSet.{u}} {w₁ w₂ : M}
    (hw₁ : memM w₁ (e I₁)) (hw₂ : memM w₂ (e I₂))
    (hsub : ∀ x : M, IsWStandard e w₁ x → IsWStandard e w₂ x)
    (A : ZFSet.{u}) [MetricSpace A] :
    ∃ Φ : BSTMetricNonstandardHull e hw₁ A → BSTMetricNonstandardHull e hw₂ A,
      Isometry Φ ∧ ∀ a : A, Φ (bstMetricHullEmbed e hw₁ A a) = bstMetricHullEmbed e hw₂ A a := by
  obtain ⟨h, _, hmap⟩ := subuniverse_subset_exists_map e hw₁ hw₂ hsub
  let U₁ := bstUltrafilter e I₁ w₁ hw₁
  let U₂ := bstUltrafilter e I₂ w₂ hw₂
  have hfilt : (U₁ : Filter I₁) = ((U₂.map h : Ultrafilter I₁) : Filter I₁) :=
    congrArg (fun U : Ultrafilter I₁ ↦ (U : Filter I₁)) hmap
  let comapSeq : FiniteSeq U₁ A → FiniteSeq U₂ A := fun f ↦
    ⟨f.1 ∘ h, let ⟨p, n, hf⟩ := (isFinitePoint_iff _ _).mp f.2
      (isFinitePoint_iff _ _).mpr ⟨p, n, by
        rw [hfilt] at hf
        exact Ultrafilter.mem_map.mp hf⟩⟩
  have hpre : ∀ f g : FiniteSeq U₁ A,
      metricHullPreDist U₂ (comapSeq f) (comapSeq g) = metricHullPreDist U₁ f g := by
    intro f g
    rw [metricHullPreDist_def, metricHullPreDist_def]
    have hns1 : ((fun i ↦ dist (f.1 i) (g.1 i)) : Filter.Germ (U₁ : Filter I₁) ℝ) ∈
        U₁.nearstandard ℝ := by
      obtain ⟨p, n, hf⟩ := (isFinitePoint_iff _ _).mp f.2
      obtain ⟨q, m, hg⟩ := (isFinitePoint_iff _ _).mp g.2
      refine PaperLib.Ultrafilter.mem_nearstandard_real_of_abs_le U₁
        (C := (n : ℝ) + dist p q + (m : ℝ)) ?_
      rw [Filter.Germ.abs_def, Filter.Germ.map_coe]
      refine Filter.Germ.coe_le.mpr ((hf.and hg).mono fun i ⟨hfi, hgi⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg dist_nonneg]
      have hd1 := dist_triangle (f.1 i) p (g.1 i)
      have hd2 := dist_triangle p q (g.1 i)
      rw [dist_comm q (g.1 i)] at hd2
      linarith
    have hmon := U₁.st_mem_monadSet hns1
    refine U₂.st_of_mem_monadSet ((U₂.coe_mem_monadSet_iff _).mpr fun u hu hmem ↦ ?_)
    have hev : ∀ᶠ i in (U₁ : Filter I₁), dist (f.1 i) (g.1 i) ∈ u :=
      (U₁.coe_mem_monadSet_iff _).mp hmon u hu hmem
    rw [hfilt] at hev
    exact Ultrafilter.mem_map.mp hev
  let Ψ : MetricNonstandardHull U₁ A → MetricNonstandardHull U₂ A :=
    Quotient.lift (fun f ↦ metricHullMk U₂ (comapSeq f)) fun f₁ f₂ hf ↦ eq_of_dist_eq_zero (by
      rw [dist_metricNonstandardHull_mk, hpre]
      have hmk : metricHullMk U₁ f₁ = metricHullMk U₁ f₂ := by
        rw [metricHullMk_def, metricHullMk_def]; exact Quotient.sound hf
      exact (dist_metricNonstandardHull_mk U₁ f₁ f₂).symm.trans (by rw [hmk, dist_self]))
  have hΨ_mk (f : FiniteSeq U₁ A) : Ψ (metricHullMk U₁ f) = metricHullMk U₂ (comapSeq f) := by
    dsimp [Ψ]; rw [metricHullMk_def]; rfl
  let Φ : BSTMetricNonstandardHull e hw₁ A → BSTMetricNonstandardHull e hw₂ A :=
    (bstMetricHullEquiv e hw₂ A).symm ∘ Ψ ∘ bstMetricHullEquiv e hw₁ A
  refine ⟨Φ, ?_, fun a ↦ ?_⟩
  · refine (bstMetricHullEquiv e hw₂ A).symm.isometry.comp
      ((Isometry.of_dist_eq fun x y ↦ by
        induction x using metricNonstandardHull_ind with | h f =>
        induction y using metricNonstandardHull_ind with | h g =>
        rw [hΨ_mk, hΨ_mk, dist_metricNonstandardHull_mk, dist_metricNonstandardHull_mk,
          hpre f g]).comp (bstMetricHullEquiv e hw₁ A).isometry)
  · simp only [Φ, Function.comp_apply, bstMetricHullEquiv_embed]
    have hcomap : Ψ (metricHullEmbed U₁ A a) = metricHullEmbed U₂ A a := by
      rw [metricHullEmbed_apply, metricHullEmbed_apply, hΨ_mk]
      apply eq_of_dist_eq_zero
      rw [dist_metricNonstandardHull_mk, metricHullPreDist_def]
      have heq : ((fun j ↦ dist ((comapSeq (FiniteSeq.const U₁ a)).1 j)
          ((FiniteSeq.const U₂ a).1 j)) : Filter.Germ (U₂ : Filter I₂) ℝ) = 0 :=
        Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun j ↦ by
          change dist ((FiniteSeq.const U₁ a).1 (h j)) ((FiniteSeq.const U₂ a).1 j) = 0
          rw [FiniteSeq.const_coe, FiniteSeq.const_coe, dist_self])
      rw [heq]
      exact U₂.st_const 0
    rw [hcomap, ← bstMetricHullEquiv_embed e hw₂ A a, IsometryEquiv.symm_apply_apply]

end BSTMetricHull

/-! ### Subsection 4.3: Uniform Nonstandard Hulls in `BST` -/

section BSTUniformHull

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- Standard `n`-ball relation for pseudometric `Δ d` on `A : ZFSet.{u}`. -/
noncomputable def uniformBallRelZF {A : ZFSet.{u}} {ι : Type v}
    (Δ : ι → PseudoMetricSpace A) (d : ι) (n : ℕ) : ZFSet.{u} :=
  (ZFSet.prod A A).sep fun p ↦
    ∃ x y : A, p = ZFSet.pair x.1 y.1 ∧ @dist A (Δ d).toDist x y < (n : ℝ)

/-- Standard `(1 / n)`-entourage relation for pseudometric `Δ d` on `A : ZFSet.{u}`. -/
noncomputable def uniformEntourageZF {A : ZFSet.{u}} {ι : Type v}
    (Δ : ι → PseudoMetricSpace A) (d : ι) (n : ℕ) : ZFSet.{u} :=
  (ZFSet.prod A A).sep fun p ↦
    ∃ x y : A, p = ZFSet.pair x.1 y.1 ∧ @dist A (Δ d).toDist x y < 1 / (n : ℝ)

@[simp]
lemma pair_mem_uniformBallRelZF_iff {A : ZFSet.{u}} {ι : Type v}
    {Δ : ι → PseudoMetricSpace A} {d : ι} {n : ℕ} {x y : A} :
    ZFSet.pair x.1 y.1 ∈ uniformBallRelZF Δ d n ↔ @dist A (Δ d).toDist x y < (n : ℝ) := by
  simp only [uniformBallRelZF, ZFSet.mem_sep, ZFSet.pair_mem_prod, x.2, y.2, and_self, true_and]
  constructor
  · rintro ⟨x', y', hpair, hdist⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hpair
    simpa [Subtype.ext hx.symm, Subtype.ext hy.symm] using hdist
  · intro hdist; exact ⟨x, y, rfl, hdist⟩

@[simp]
lemma pair_mem_uniformEntourageZF_iff {A : ZFSet.{u}} {ι : Type v}
    {Δ : ι → PseudoMetricSpace A} {d : ι} {n : ℕ} {x y : A} :
    ZFSet.pair x.1 y.1 ∈ uniformEntourageZF Δ d n ↔
      @dist A (Δ d).toDist x y < 1 / (n : ℝ) := by
  simp only [uniformEntourageZF, ZFSet.mem_sep, ZFSet.pair_mem_prod, x.2, y.2, and_self, true_and]
  constructor
  · rintro ⟨x', y', hpair, hdist⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hpair
    simpa [Subtype.ext hx.symm, Subtype.ext hy.symm] using hdist
  · intro hdist; exact ⟨x, y, rfl, hdist⟩

/-- **Standardization of $B$ (Subsection 4.3)**:
$B = {}^{\st}\{ f \in A^I \mid f(w) \text{ is finite for all standard } d \in \Delta \}$. -/
noncomputable def bstUniformFiniteSet (I : ZFSet.{u}) (w : M)
    (A : ZFSet.{u}) {ι : Type v} (Δ : ι → PseudoMetricSpace A) : ZFSet.{u} :=
  stdSep e (ZFSet.funs I A) fun g ↦
    ∀ d : ι, ∃ p : A, ∃ n : ℕ, pairMemM e (appM e g w) (e p.1) (e (uniformBallRelZF Δ d n))

@[simp]
lemma zfFun_mem_bstUniformFiniteSet_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) (f : I → A) :
    zfFun I (fun i ↦ (f i).1) ∈ bstUniformFiniteSet e I w A Δ ↔
      IsUniformFinitePoint (bstUltrafilter e I w hw) Δ f := by
  have hmem_funs : zfFun I (fun i ↦ (f i).1) ∈ ZFSet.funs I A :=
    zfFunEquiv_apply I A f ▸ (zfFunEquiv I A f).2
  simp only [bstUniformFiniteSet, mem_stdSep_iff, hmem_funs, true_and]
  rw [isUniformFinitePoint_iff]
  refine forall_congr' fun d ↦ exists_congr fun p ↦ exists_congr fun n ↦ ?_
  rw [← evalAt_def e I (fun i ↦ (f i).1) w,
    pairMemM_evalAt_e_std_iff e hw (fun i ↦ (f i).1) p.1 (uniformBallRelZF Δ d n)]
  simp only [pair_mem_uniformBallRelZF_iff]

/-- Equivalence between `bstUniformFiniteSet e I w A Δ` and
`UniformFiniteSeq (bstUltrafilter e I w hw) Δ`. -/
noncomputable def bstUniformFiniteEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) :
    ↥(bstUniformFiniteSet e I w A Δ) ≃ UniformFiniteSeq (bstUltrafilter e I w hw) Δ where
  toFun g :=
    let hg := (mem_stdSep_iff e).mp g.2
    let f := (zfFunEquiv I A).symm ⟨g.1, hg.1⟩
    ⟨f, (zfFun_mem_bstUniformFiniteSet_iff e hw Δ f).mp (by
      have hg2 := g.2
      rwa [← zfFun_zfFunEquiv_symm I A ⟨g.1, hg.1⟩] at hg2)⟩
  invFun f :=
    ⟨zfFun I (fun i ↦ (f.1 i).1), (zfFun_mem_bstUniformFiniteSet_iff e hw Δ f.1).mpr f.2⟩
  left_inv g := by
    apply Subtype.ext
    exact zfFun_zfFunEquiv_symm I A ⟨g.1, ((mem_stdSep_iff e).mp g.2).1⟩
  right_inv f := by
    apply Subtype.ext
    apply (zfFunEquiv I A).injective
    apply Subtype.ext
    rw [zfFunEquiv_apply, zfFun_zfFunEquiv_symm]
    exact (zfFunEquiv_apply I A f.1).symm

/-- Equivalence relation $E$ on `bstUniformFiniteSet e I w A Δ`. -/
def bstUniformHullRel (I : ZFSet.{u}) (w : M) {A : ZFSet.{u}} {ι : Type v}
    (Δ : ι → PseudoMetricSpace A) (g₁ g₂ : ↥(bstUniformFiniteSet e I w A Δ)) : Prop :=
  ∀ d : ι, ∀ n : ℕ, 0 < n →
    pairMemM e (appM e (e g₁.1) w) (appM e (e g₂.1) w) (e (uniformEntourageZF Δ d n))

lemma bstUniformHullRel_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} {Δ : ι → PseudoMetricSpace A}
    (g₁ g₂ : ↥(bstUniformFiniteSet e I w A Δ)) :
    bstUniformHullRel e I w Δ g₁ g₂ ↔
      uniformHullRel (bstUltrafilter e I w hw) Δ
        (bstUniformFiniteEquiv e hw Δ g₁) (bstUniformFiniteEquiv e hw Δ g₂) := by
  rw [bstUniformHullRel, uniformHullRel_def]
  refine forall_congr' fun d ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦ ?_
  have hg₁ : g₁.1 = zfFun I (fun i ↦ ((bstUniformFiniteEquiv e hw Δ g₁).1 i).1) :=
    (zfFun_zfFunEquiv_symm I A ⟨g₁.1, ((mem_stdSep_iff e).mp g₁.2).1⟩).symm
  have hg₂ : g₂.1 = zfFun I (fun i ↦ ((bstUniformFiniteEquiv e hw Δ g₂).1 i).1) :=
    (zfFun_zfFunEquiv_symm I A ⟨g₂.1, ((mem_stdSep_iff e).mp g₂.2).1⟩).symm
  conv_lhs => rw [hg₁, hg₂]
  rw [← evalAt_def e I _ w, ← evalAt_def e I _ w, pairMemM_evalAt_evalAt_std_iff e hw]
  simp only [pair_mem_uniformEntourageZF_iff]

/-- Setoid $(B, E)$ for the `BST`-standardized uniform nonstandard hull. -/
def bstUniformHullSetoid {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) :
    Setoid ↥(bstUniformFiniteSet e I w A Δ) where
  r := bstUniformHullRel e I w Δ
  iseqv :=
    { refl := fun g ↦ (bstUniformHullRel_iff e hw g g).mpr
        ((equivalence_uniformHullRel (bstUltrafilter e I w hw) Δ).refl _)
      symm := fun h ↦ (bstUniformHullRel_iff e hw _ _).mpr
        ((equivalence_uniformHullRel (bstUltrafilter e I w hw) Δ).symm
          ((bstUniformHullRel_iff e hw _ _).mp h))
      trans := fun h₁ h₂ ↦ (bstUniformHullRel_iff e hw _ _).mpr
        ((equivalence_uniformHullRel (bstUltrafilter e I w hw) Δ).trans
          ((bstUniformHullRel_iff e hw _ _).mp h₁)
          ((bstUniformHullRel_iff e hw _ _).mp h₂)) }

/-- **Uniform Nonstandard Hull in `BST` (Subsection 4.3)**: $\widehat{M} = B / E$. -/
@[expose] def BSTUniformNonstandardHull {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) : Type (u + 1) :=
  Quotient (bstUniformHullSetoid e hw Δ)

/-- Induced pseudometric `\widehat{D}_d` on `BSTUniformNonstandardHull e hw Δ`. -/
@[instance_reducible]
noncomputable def bstUniformHullPseudoMetric {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) (d : ι) :
    PseudoMetricSpace (BSTUniformNonstandardHull e hw Δ) where
  dist := Quotient.lift₂
    (fun g₁ g₂ ↦ uniformHullPreDist (bstUltrafilter e I w hw) Δ d
      (bstUniformFiniteEquiv e hw Δ g₁) (bstUniformFiniteEquiv e hw Δ g₂))
    fun _ _ _ _ h₁ h₂ ↦
      uniformHullPreDist_respects (bstUltrafilter e I w hw) Δ d
        ((uniformHullSetoid_iff (bstUltrafilter e I w hw) Δ).mpr
          ((bstUniformHullRel_iff e hw _ _).mp h₁))
        ((uniformHullSetoid_iff (bstUltrafilter e I w hw) Δ).mpr
          ((bstUniformHullRel_iff e hw _ _).mp h₂))
  dist_self x := Quotient.inductionOn x fun _ ↦ uniformHullPreDist_self _ _ _ _
  dist_comm x y := Quotient.inductionOn₂ x y fun _ _ ↦ uniformHullPreDist_comm _ _ _ _ _
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦
    uniformHullPreDist_triangle _ _ _ _ _ _

noncomputable instance instUniformSpaceBSTUniformNonstandardHull
    {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) {A : ZFSet.{u}} {ι : Type v}
    (Δ : ι → PseudoMetricSpace A) :
    UniformSpace (BSTUniformNonstandardHull e hw Δ) :=
  ⨅ d : ι, (bstUniformHullPseudoMetric e hw Δ d).toUniformSpace

/-- Canonical embedding `c : A → BSTUniformNonstandardHull e hw Δ`. -/
noncomputable def bstUniformHullEmbed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) (a : A) :
    BSTUniformNonstandardHull e hw Δ :=
  Quotient.mk (bstUniformHullSetoid e hw Δ)
    ((bstUniformFiniteEquiv e hw Δ).symm (UniformFiniteSeq.const (bstUltrafilter e I w hw) Δ a))

/-- Canonical uniform equivalence between `BSTUniformNonstandardHull e hw Δ` and
`UniformNonstandardHull (bstUltrafilter e I w hw) Δ`. -/
noncomputable def bstUniformHullEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) :
    BSTUniformNonstandardHull e hw Δ ≃ UniformNonstandardHull (bstUltrafilter e I w hw) Δ where
  toFun := Quotient.lift (fun g ↦ Quotient.mk _ (bstUniformFiniteEquiv e hw Δ g))
    fun _ _ h ↦ Quotient.sound ((uniformHullSetoid_iff (bstUltrafilter e I w hw) Δ).mpr
      ((bstUniformHullRel_iff e hw _ _).mp h))
  invFun := Quotient.lift (fun f ↦ Quotient.mk _ ((bstUniformFiniteEquiv e hw Δ).symm f))
    fun _ _ h ↦ Quotient.sound (by
      change bstUniformHullRel e I w Δ _ _
      rw [bstUniformHullRel_iff e hw]
      simpa only [Equiv.apply_symm_apply] using
        (uniformHullSetoid_iff (bstUltrafilter e I w hw) Δ).mp h)
  left_inv x := Quotient.inductionOn x fun g ↦ Quotient.sound (by
    change bstUniformHullRel e I w Δ _ _
    rw [bstUniformHullRel_iff e hw]
    simp only [Equiv.apply_symm_apply]
    exact (equivalence_uniformHullRel (bstUltrafilter e I w hw) Δ).refl _)
  right_inv y := Quotient.inductionOn y fun f ↦ Quotient.sound
    ((uniformHullSetoid_iff (bstUltrafilter e I w hw) Δ).mpr (by
      simp only [Equiv.apply_symm_apply]
      exact (equivalence_uniformHullRel (bstUltrafilter e I w hw) Δ).refl _))

/-- Evaluation of `bstUniformHullEquiv` on a quotient class `⟦g⟧`. -/
theorem bstUniformHullEquiv_mk {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A)
    (g : ↥(bstUniformFiniteSet e I w A Δ)) :
    bstUniformHullEquiv e hw Δ (Quotient.mk (bstUniformHullSetoid e hw Δ) g) =
      Quotient.mk (uniformHullSetoid (bstUltrafilter e I w hw) Δ)
        (bstUniformFiniteEquiv e hw Δ g) := by
  rfl

@[simp]
theorem bstUniformHullEquiv_embed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) (a : A) :
    bstUniformHullEquiv e hw Δ (bstUniformHullEmbed e hw Δ a) =
      uniformHullEmbed (bstUltrafilter e I w hw) Δ a := by
  rw [uniformHullEmbed_apply, bstUniformHullEmbed, bstUniformHullEquiv_mk,
    Equiv.apply_symm_apply]

theorem isUniformInducing_bstUniformHullEquiv {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) :
    IsUniformInducing (bstUniformHullEquiv e hw Δ) := by
  refine ⟨?_⟩
  change Filter.comap
      (fun x ↦ (bstUniformHullEquiv e hw Δ x.1, bstUniformHullEquiv e hw Δ x.2))
      𝓤[⨅ d : ι, (uniformHullPseudoMetric (bstUltrafilter e I w hw) Δ d).toUniformSpace] =
    𝓤[⨅ d : ι, (bstUniformHullPseudoMetric e hw Δ d).toUniformSpace]
  rw [iInf_uniformity, iInf_uniformity, Filter.comap_iInf]
  refine iInf_congr fun d ↦ ?_
  have hiso : @Isometry (BSTUniformNonstandardHull e hw Δ)
      (UniformNonstandardHull (bstUltrafilter e I w hw) Δ)
      (bstUniformHullPseudoMetric e hw Δ d).toPseudoEMetricSpace
      (uniformHullPseudoMetric (bstUltrafilter e I w hw) Δ d).toPseudoEMetricSpace
      (bstUniformHullEquiv e hw Δ) := by
    refine @Isometry.of_dist_eq _ _ (bstUniformHullPseudoMetric e hw Δ d)
      (uniformHullPseudoMetric (bstUltrafilter e I w hw) Δ d) _ fun x y ↦ ?_
    induction x using Quotient.inductionOn with | h g₁ =>
    induction y using Quotient.inductionOn with | h g₂ =>
    rw [bstUniformHullEquiv_mk, bstUniformHullEquiv_mk, dist_uniformHullPseudoMetric_mk]
    rfl
  have hUi_d := @Isometry.isUniformInducing _ _
    (bstUniformHullPseudoMetric e hw Δ d).toPseudoEMetricSpace
    (uniformHullPseudoMetric (bstUltrafilter e I w hw) Δ d).toPseudoEMetricSpace _ hiso
  exact @IsUniformInducing.comap_uniformity _ _
    (bstUniformHullPseudoMetric e hw Δ d).toUniformSpace
    (uniformHullPseudoMetric (bstUltrafilter e I w hw) Δ d).toUniformSpace _ hUi_d

/-- **Theorem 4.8 (Part 1, `nshulls2`, `BST` formulation)**:
`BSTUniformNonstandardHull e hw Δ` is Hausdorff. -/
theorem t2Space_bstUniformNonstandardHull {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A) :
    T2Space (BSTUniformNonstandardHull e hw Δ) := by
  have : T2Space (UniformNonstandardHull (bstUltrafilter e I w hw) Δ) :=
    t2Space_uniformNonstandardHull (bstUltrafilter e I w hw) Δ
  have hEmb : IsUniformEmbedding (bstUniformHullEquiv e hw Δ) :=
    ⟨isUniformInducing_bstUniformHullEquiv e hw Δ, (bstUniformHullEquiv e hw Δ).injective⟩
  exact hEmb.isEmbedding.t2Space

/-- **Theorem 4.8 (Part 2, `nshulls2`, `BST` formulation)**:
If `Δ` separates points of `A`, then `bstUniformHullEmbed e hw Δ` is a uniform embedding. -/
theorem isUniformEmbedding_bstUniformHullEmbed {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type v} (Δ : ι → PseudoMetricSpace A)
    (hsep : ∀ x y : A, (∀ d : ι, @dist A (Δ d).toDist x y = 0) → x = y) :
    @IsUniformEmbedding ↥A (BSTUniformNonstandardHull e hw Δ) (uniformSpaceOfFamily Δ) _
      (bstUniformHullEmbed e hw Δ) := by
  let : UniformSpace ↥A := uniformSpaceOfFamily Δ
  have hemb := isUniformEmbedding_uniformHullEmbed (bstUltrafilter e I w hw) Δ hsep
  have hcomp : bstUniformHullEquiv e hw Δ ∘ bstUniformHullEmbed e hw Δ =
      uniformHullEmbed (bstUltrafilter e I w hw) Δ := by
    ext a
    rw [Function.comp_apply, uniformHullEmbed_apply, bstUniformHullEmbed,
      bstUniformHullEquiv_mk, Equiv.apply_symm_apply]
  have hUi := isUniformInducing_bstUniformHullEquiv e hw Δ
  refine ⟨⟨?_⟩, fun x y hxy ↦ hemb.injective (by
    have h1 := congrArg (bstUniformHullEquiv e hw Δ) hxy
    simp only [bstUniformHullEquiv_embed] at h1
    exact h1)⟩
  rw [← hUi.comap_uniformity, Filter.comap_comap]
  have hmap : (fun x : ↥A × ↥A ↦ ((bstUniformHullEquiv e hw Δ) (bstUniformHullEmbed e hw Δ x.1),
      (bstUniformHullEquiv e hw Δ) (bstUniformHullEmbed e hw Δ x.2))) =
      fun x : ↥A × ↥A ↦ (uniformHullEmbed (bstUltrafilter e I w hw) Δ x.1,
        uniformHullEmbed (bstUltrafilter e I w hw) Δ x.2) := by
    ext ⟨x, y⟩ <;> simp only [bstUniformHullEquiv_embed]
  change Filter.comap
      (fun x : ↥A × ↥A ↦ ((bstUniformHullEquiv e hw Δ) (bstUniformHullEmbed e hw Δ x.1),
        (bstUniformHullEquiv e hw Δ) (bstUniformHullEmbed e hw Δ x.2)))
      (𝓤 (UniformNonstandardHull (bstUltrafilter e I w hw) Δ)) = 𝓤 ↥A
  rw [hmap]
  exact hemb.comap_uniformity

/-- **Theorem 4.8 (Part 3, `nshulls2`, `BST` formulation)**:
If `w ∈_M e I` is `(max #ι ℵ₀)⁺`-good (`IsKappaPlusGoodW e I w hw (max #ι ℵ₀)`), then
`BSTUniformNonstandardHull e hw Δ` is a complete uniform space. -/
theorem completeSpace_bstUniformNonstandardHull {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {A : ZFSet.{u}} {ι : Type u} (Δ : ι → PseudoMetricSpace A)
    (hgood : IsKappaPlusGoodW e I w hw (max #ι (ℵ₀ : Cardinal.{u}))) :
    CompleteSpace (BSTUniformNonstandardHull e hw Δ) := by
  obtain ⟨hinc, hkap⟩ := (isKappaPlusGoodW_iff e).mp hgood
  have : CompleteSpace (UniformNonstandardHull (bstUltrafilter e I w hw) Δ) :=
    completeSpace_uniformNonstandardHull (bstUltrafilter e I w hw) Δ hinc hkap
  have hUi := isUniformInducing_bstUniformHullEquiv e hw Δ
  let eqv := bstUniformHullEquiv e hw Δ
  have hInvUc : UniformContinuous eqv.symm := by
    rw [UniformContinuous, ← hUi.comap_uniformity, Filter.tendsto_comap_iff]
    have hid : (fun p ↦ (eqv (eqv.symm p.1), eqv (eqv.symm p.2))) = id := by
      ext ⟨x, y⟩ <;> simp [eqv]
    change Filter.Tendsto (fun p ↦ (eqv (eqv.symm p.1), eqv (eqv.symm p.2)))
      (𝓤 (UniformNonstandardHull (bstUltrafilter e I w hw) Δ)) _
    rw [hid]
    exact Filter.tendsto_id
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hℱ.map hUi.uniformContinuous)
  refine ⟨eqv.symm y, ?_⟩
  have h1 : ℱ = (ℱ.map eqv).map eqv.symm := by
    rw [Filter.map_map]
    simp [eqv]
  rw [h1]
  exact (Filter.map_mono hy).trans hInvUc.continuous.continuousAt

end BSTUniformHull

/-! ### Subsection 4.4: Internal Normed Vector Spaces in `BST` -/

section BSTInternalNormedHull

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- **Subsection 4.4 (`inthulls`, `BST` completeness)**: If `w ∈_M e I` is good (`IsGoodW e w`),
then for any internal family of normed vector spaces `E : I → Type v`, the nonstandard hull
`InternalNormedHull (bstUltrafilter e I w hw) E` is a Banach space (`CompleteSpace`). -/
theorem completeSpace_internalNormedHull_of_isGoodW {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (hgood : IsGoodW e w) (E : I → Type v) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] :
    CompleteSpace (InternalNormedHull (bstUltrafilter e I w hw) E) :=
  completeSpace_internalNormedHull (bstUltrafilter e I w hw) E
    ((isGoodW_iff_isCountablyIncomplete e hw).mp hgood)

end BSTInternalNormedHull

/-! ### Subsection 4.7: Hyperreals and External Numbers via `ℝ^I / w` -/

section BSTExternalNumbers

/-- Canonical standard set `ZFSet.powerset ZFSet.omega.{u}` of cardinality `continuum = #ℝ`. -/
noncomputable def realZF : ZFSet.{u} :=
  ZFSet.powerset ZFSet.omega.{u}

/-- Canonical bijection `↥realZF.{u} ≃ ℝ` identifying `ZFSet.powerset ZFSet.omega` with `ℝ`. -/
noncomputable def realZFEquiv : ↥realZF.{u} ≃ ℝ := by
  classical
  have h1 : #(↥realZF.{u}) = Cardinal.continuum.{u + 1} := by
    have hpow : ↥realZF.{u} ≃ Set ↥ZFSet.omega.{u} :=
      { toFun := fun S ↦ { x : ↥ZFSet.omega.{u} | x.1 ∈ S.1 }
        invFun := fun A ↦ ⟨ZFSet.omega.{u}.sep fun x ↦ ∃ hx : x ∈ ZFSet.omega.{u}, ⟨x, hx⟩ ∈ A,
          ZFSet.mem_powerset.mpr fun _ hx ↦ (ZFSet.mem_sep.mp hx).1⟩
        left_inv := fun S ↦ by
          apply Subtype.ext; ext x
          simp only [ZFSet.mem_sep, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, _, hx⟩ ↦ hx,
            fun hx ↦ ⟨ZFSet.mem_powerset.mp S.2 hx, ZFSet.mem_powerset.mp S.2 hx, hx⟩⟩
        right_inv := fun A ↦ by
          ext x
          simp only [Set.mem_ofPred_eq, ZFSet.mem_sep]
          exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨x.2, x.2, hx⟩⟩ }
    have hnat : ↥ZFSet.omega.{u} ≃ ULift.{u + 1, 0} ℕ :=
      zfOmegaEquivNat.trans Equiv.ulift.symm
    rw [Cardinal.mk_congr hpow, Cardinal.mk_set, Cardinal.mk_congr hnat, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  have h2 : Cardinal.lift.{u + 1, 0} #ℝ = #(↥realZF.{u}) := by
    rw [h1, Cardinal.mk_real, Cardinal.lift_continuum]
  exact (Cardinal.eq.mp h2).some.symm.trans Equiv.ulift

/-- **Subsection 4.7 (`BST` coding of ${}^*\mathbb{R}$)**: `quotientW e I w realZF`
($\mathbb{R}^I / w$) is canonically equivalent to the hyperreals
`Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ`. -/
noncomputable def bstHyperrealEquiv {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) :
    quotientW e I w realZF.{u} ≃ Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ :=
  (quotientWEquivUltrapower e hw realZF.{u}).trans
    { toFun := Filter.Germ.map realZFEquiv
      invFun := Filter.Germ.map realZFEquiv.symm
      left_inv := fun x ↦ Filter.Germ.inductionOn x fun f ↦ by
        simp only [Filter.Germ.map_coe, Filter.Germ.coe_eq]
        exact Filter.Eventually.of_forall fun i ↦ by simp
      right_inv := fun y ↦ Filter.Germ.inductionOn y fun f ↦ by
        simp only [Filter.Germ.map_coe, Filter.Germ.coe_eq]
        exact Filter.Eventually.of_forall fun i ↦ by simp }

/-- Evaluation of `bstHyperrealEquiv` on a quotient class `⟦f⟧`. -/
@[simp]
theorem bstHyperrealEquiv_mk {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (f : I → realZF.{u}) :
    bstHyperrealEquiv e hw (Quotient.mk (eqWSetoid e I w realZF.{u}) f) =
      ((fun i ↦ realZFEquiv (f i)) : Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ) := by
  dsimp [bstHyperrealEquiv]
  rw [quotientWEquivUltrapower_mk]
  rfl

/-- Inverse evaluation of `bstHyperrealEquiv` on a hyperreal germ `⟦g⟧`. -/
@[simp]
theorem bstHyperrealEquiv_symm_coe {M : Type w} [Language.set.Structure M]
    (e : ZFSet.{u} ↪ₑ[Language.set] M) {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (g : I → ℝ) :
    (bstHyperrealEquiv e hw).symm
        (g : Filter.Germ (bstUltrafilter e I w hw : Filter I) ℝ) =
      Quotient.mk (eqWSetoid e I w realZF.{u}) (fun i ↦ realZFEquiv.symm (g i)) := by
  rw [Equiv.symm_apply_eq, bstHyperrealEquiv_mk]
  simp only [Equiv.apply_symm_apply]

end BSTExternalNumbers

end Papers.arxiv_2301_00367
