module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. K. Das, "On sparse solution of
   tensor complementarity problem", arXiv:2304.11986, https://arxiv.org/abs/2304.11986. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11986.Defs

import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Nonemptiness and Boundedness of the Regularized Local Minimizer Set

Formalizes Theorem 3.5 of `arXiv:2304.11986` (*On sparse
solution of tensor complementarity problem*, R. Deb and A. K. Das, 2023) under standard Lean
axioms: for every hypermatrix `A : Hypermatrix m V ℝ`, vector `q : V → ℝ`, and positive parameters
`p, t > 0`, the set of local minimizers of the `ℓ_p`-regularized Fischer–Burmeister merit function
`regObj p t A q` is nonempty and bounded.

## Proof outline

1. **Nonemptiness**: By continuity (`continuous_regObj`) and the coercivity box estimate
   (`regObj_gt_of_not_mem_box`), `regObj p t A q` attains a global minimum on a compact cube
   `[-R, R]^V`, which is also a global—hence local—minimizer on `V → ℝ`.
2. **Constancy along local-minimizer curves**: Any continuous function `g : ℝ → ℝ` on `(0, δ)`
   every point of which is a local minimizer of `g` is constant on `(0, δ)`.
3. **O-minimal definability and curve selection**: In the o-minimal exponential structure
   `Real.expOMinimalStructure`, the function `regObj p t A' q'` on `Fin n → ℝ`, its local minimizer
   set `S_loc`, and the image `X = Φ '' S_loc ⊆ (-1, 1)^n` under the algebraic diffeomorphism
   `Φ u i = u i / √(1 + u i ^ 2)` are definable. If `S_loc` were unbounded, `closure X \ X` would
   contain a boundary point `x₀` with some `|x₀ i₀| ≥ 1`. Continuous definable curve selection in
   `Real.expOMinimalStructure.lang` yields a continuous curve `γ : (0, δ) → X` approaching `x₀` as
   `s → 0⁺`. Pulling back `η = Ψ ∘ γ : (0, δ) → S_loc` produces an unbounded curve on which
   `regObj p t A' q'` is constant, contradicting coercivity.

## Main declarations

* `regLocalMinimizerSet_nonempty_and_bounded`: Theorem 3.5,
  proving nonemptiness and boundedness of `{u : V → ℝ | IsLocalMinimizer (regObj p t A q) u}`.

## Source correspondence

* `main.tex` (`arXiv:2304.11986v1`):
  - Section 3, Theorem 3.5 (`main.tex:388-395`):
    `regLocalMinimizerSet_nonempty_and_bounded`.
-/

open Filter Set MvPolynomial
open scoped Topology

namespace Papers.arxiv_2304_11986

public section

/-! ### Nonemptiness via Coercivity and Compactness -/

private lemma regLocalMinimizerSet_nonempty {m : ℕ} {V : Type*} [Fintype V]
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    {u : V → ℝ | IsLocalMinimizer (regObj p t A q) u}.Nonempty := by
  set c : ℝ := regObj p t A q 0
  have hc : 0 ≤ c := regObj_nonneg p ht.le A q 0
  let R : ℝ := ((c + 1) / t) ^ ((1 : ℝ) / p)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  let K : Set (V → ℝ) := Set.pi Set.univ fun _ : V ↦ Set.Icc (-R) R
  have h0K : (0 : V → ℝ) ∈ K := Set.mem_univ_pi.mpr fun _ ↦ by
    simp only [Pi.zero_apply, Set.mem_Icc]
    exact ⟨by linarith, hR.le⟩
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨uStar, _, huStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0K⟩ (continuous_regObj hp t A q).continuousOn
  have hglobal : IsMinOn (regObj p t A q) Set.univ uStar := by
    intro v _
    by_cases hvK : v ∈ K
    · exact huStar_min hvK
    · have hgt : c + 1 < regObj p t A q v := regObj_gt_of_not_mem_box hp ht hc A q v hvK
      have hle0 : regObj p t A q uStar ≤ c := huStar_min h0K
      exact le_of_lt (hle0.trans_lt ((lt_add_one c).trans hgt))
  exact ⟨uStar, hglobal.isLocalMin Filter.univ_mem⟩

/-! ### Elementary Constancy Lemma for Continuous Curves of Local Minimizers -/

private lemma localMin_ge_left {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b))
    (hloc : ∀ s ∈ Set.Icc a b, IsLocalMin g s) :
    g b ≤ g a := by
  by_contra hlt
  push Not at hlt
  set m : ℝ := (g a + g b) / 2
  have ham : g a < m := by dsimp only [m]; linarith
  have hmb : m < g b := by dsimp only [m]; linarith
  let E : Set ℝ := Set.Icc a b ∩ g ⁻¹' Set.Ici m
  have hbE : b ∈ E := ⟨⟨hab.le, le_rfl⟩, hmb.le⟩
  have hE_bdd : BddBelow E := ⟨a, fun s hs ↦ hs.1.1⟩
  have hE_closed : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set z : ℝ := sInf E
  have hzE : z ∈ E := hE_closed.csInf_mem ⟨b, hbE⟩ hE_bdd
  have haz : a < z := lt_of_le_of_ne hzE.1.1 fun h ↦ by
    have : m ≤ g a := h ▸ hzE.2
    linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (hloc z hzE.1)
  let s' : ℝ := max a (z - r / 2)
  have hs'_ge_a : a ≤ s' := le_max_left _ _
  have hs'_lt_z : s' < z := max_lt haz (by linarith)
  have hs'_le_b : s' ≤ b := hs'_lt_z.le.trans hzE.1.2
  have hs'_ball : s' ∈ Metric.ball z r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hs'_ge : z - r / 2 ≤ s' := le_max_right _ _
    constructor <;> linarith
  have hs'_E : s' ∈ E := ⟨⟨hs'_ge_a, hs'_le_b⟩, hzE.2.trans (hr_ball hs'_ball)⟩
  exact hs'_lt_z.not_ge (csInf_le hE_bdd hs'_E)

private lemma eq_of_continuousOn_Ioo_of_isLocalMin {δ : ℝ} {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ioo 0 δ))
    (hloc : ∀ s ∈ Set.Ioo 0 δ, IsLocalMin g s)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 δ) (hs₂ : s₂ ∈ Set.Ioo 0 δ) :
    g s₁ = g s₂ := by
  have haux : ∀ a b : ℝ, a < b → a ∈ Set.Ioo 0 δ → b ∈ Set.Ioo 0 δ → g a = g b := by
    intro a b hab ha hb
    have hsub : Set.Icc a b ⊆ Set.Ioo 0 δ :=
      fun s hs ↦ ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hle1 : g b ≤ g a :=
      localMin_ge_left hab (hcont.mono hsub) fun s hs ↦ hloc s (hsub hs)
    let f : ℝ → ℝ := fun s ↦ a + b - s
    have hf_cont : Continuous f := continuous_const.sub continuous_id
    have hf_maps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b) := by
      intro s hs
      exact ⟨by dsimp [f]; linarith [hs.2], by dsimp [f]; linarith [hs.1]⟩
    have hrev_cont : ContinuousOn (g ∘ f) (Set.Icc a b) :=
      (hcont.mono hsub).comp hf_cont.continuousOn hf_maps
    have hrev_loc : ∀ s ∈ Set.Icc a b, IsLocalMin (g ∘ f) s := by
      intro s hs
      exact (hloc (f s) (hsub (hf_maps hs))).comp_continuous hf_cont.continuousAt
    have hle2 : (g ∘ f) b ≤ (g ∘ f) a := localMin_ge_left hab hrev_cont hrev_loc
    have hfa : f a = b := by dsimp [f]; ring
    have hfb : f b = a := by dsimp [f]; ring
    simp only [Function.comp_apply, hfa, hfb] at hle2
    exact le_antisymm hle2 hle1
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · exact haux s₁ s₂ h hs₁ hs₂
  · rfl
  · exact (haux s₂ s₁ h hs₂ hs₁).symm

/-! ### Definability Calculus in `Real.expOMinimalStructure` -/

private noncomputable abbrev D_exp : Real.OMinimalStructure := Real.expOMinimalStructure

private lemma isDefinable_iInter_fin {k n : ℕ} {F : Fin k → Set (Fin n → ℝ)}
    (hF : ∀ i : Fin k, D_exp.IsDefinable (F i)) :
    D_exp.IsDefinable (⋂ i : Fin k, F i) := by
  induction k with
  | zero => exact (Real.OMinimalStructure.IsDefinable.univ D_exp n).of_eq (by ext x; simp)
  | succ k ih =>
    exact ((hF 0).inter (ih fun i ↦ hF i.succ)).of_eq (by
      ext x
      simpa only [Set.mem_inter_iff, Set.mem_iInter] using (@Fin.forall_fin_succ k (x ∈ F ·)).symm)

private lemma isDefinable_forall_append {n m : ℕ} {A : Set (Fin (n + m) → ℝ)}
    (hA : D_exp.IsDefinable A) :
    D_exp.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  hA.compl.exists_append.compl.of_eq (by ext x; simp)

private lemma isDefinableFun_comp1 {n : ℕ} {U : Set (Fin n → ℝ)} {V : Set (Fin 1 → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin 1 → ℝ) → ℝ}
    (hg : D_exp.IsDefinableFun V g) (hf : D_exp.IsDefinableFun U f)
    (hUV : ∀ x ∈ U, ![f x] ∈ V) :
    D_exp.IsDefinableFun U (fun x ↦ g ![f x]) :=
  hg.comp_map (f := fun x ↦ ![f x])
    ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩ hUV

private lemma isDefinableFun_sqrt_unary :
    D_exp.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0} (fun x ↦ Real.sqrt (x 0)) := by
  refine ((Real.OMinimalStructure.IsDefinable.const_le_coord D_exp 0 (1 : Fin 2)).inter
    (Real.OMinimalStructure.IsDefinable.poly_zero D_exp (X 1 ^ 2 - X 0))).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_sub, map_pow, eval_X, sub_eq_zero,
    Fin.init, Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
  refine ⟨fun ⟨hz1, hsq⟩ ↦ ⟨hsq ▸ sq_nonneg (z 1), by rw [← hsq, Real.sqrt_sq hz1]⟩,
    fun ⟨hz0, heq⟩ ↦ ⟨heq ▸ Real.sqrt_nonneg _, heq ▸ Real.sq_sqrt hz0⟩⟩

private lemma isDefinableFun_sqrt {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : D_exp.IsDefinableFun U f) (hnn : ∀ x ∈ U, 0 ≤ f x) :
    D_exp.IsDefinableFun U (fun x ↦ Real.sqrt (f x)) :=
  isDefinableFun_comp1 isDefinableFun_sqrt_unary hf fun x hx ↦ hnn x hx

private lemma isDefinableFun_abs_rpow_unary {p : ℝ} (hp : 0 < p) :
    D_exp.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ |x 0| ^ p) := by
  let U₁ : Set (Fin 1 → ℝ) := {x | x 0 = 0}
  have hU₁ : D_exp.IsDefinable U₁ :=
    (Real.OMinimalStructure.IsDefinable.poly_zero D_exp (X 0)).of_eq (by ext x; simp [U₁])
  let U₂ : Set (Fin 1 → ℝ) := U₁ᶜ
  have hU₂ : D_exp.IsDefinable U₂ := hU₁.compl
  have hf₁ : D_exp.IsDefinableFun U₁ (fun _ ↦ (0 : ℝ)) :=
    Real.OMinimalStructure.IsDefinableFun.const hU₁ 0
  have habs : D_exp.IsDefinableFun U₂ (fun x : Fin 1 → ℝ ↦ |x 0|) :=
    (Real.OMinimalStructure.IsDefinableFun.proj hU₂ 0).abs
  have hlog : D_exp.IsDefinableFun U₂ (fun x : Fin 1 → ℝ ↦ Real.log |x 0|) :=
    isDefinableFun_comp1 Real.isDefinableFun_log_expOMinimalStructure habs fun x hx ↦
      abs_pos.mpr hx
  have hexp_unary : D_exp.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) :=
    Real.isExpansion_expOMinimalStructure Real.expUnaryFun_mem_expFunctionFamily
  have hf₂ : D_exp.IsDefinableFun U₂ (fun x : Fin 1 → ℝ ↦ Real.exp (Real.log |x 0| * p)) :=
    isDefinableFun_comp1 hexp_unary
      (hlog.mul (Real.OMinimalStructure.IsDefinableFun.const hU₂ p)) (fun _ _ ↦ trivial)
  have hglue := hf₁.glue hf₂ (h := fun x : Fin 1 → ℝ ↦ |x 0| ^ p)
    (fun x hx ↦ by simp [U₁] at hx; simp [hx, Real.zero_rpow hp.ne'])
    (fun x hx ↦ Real.rpow_def_of_pos (abs_pos.mpr hx.1) p)
  exact hglue.of_eq (by rw [Set.union_compl_self])

private lemma isDefinableFun_abs_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D_exp.IsDefinableFun U f) :
    D_exp.IsDefinableFun U (fun x ↦ |f x| ^ p) :=
  isDefinableFun_comp1 (isDefinableFun_abs_rpow_unary hp) hf (fun _ _ ↦ trivial)

private lemma isDefinableFun_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Fin n → ℝ)} (hU : D_exp.IsDefinable U) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, D_exp.IsDefinableFun U (f i)) :
    D_exp.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Real.OMinimalStructure.IsDefinableFun.const hU 0
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isDefinableFun_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Fin n → ℝ)} (hU : D_exp.IsDefinable U) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, D_exp.IsDefinableFun U (f i)) :
    D_exp.IsDefinableFun U (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using Real.OMinimalStructure.IsDefinableFun.const hU 1
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) =
        fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isDefinable_le_of_isDefinableFun {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : D_exp.IsDefinableFun Set.univ f) (hg : D_exp.IsDefinableFun Set.univ g) :
    D_exp.IsDefinable {x : Fin n → ℝ | f x ≤ g x} := by
  have hdiff : D_exp.IsDefinableFun Set.univ (fun x ↦ g x - f x) := hg.sub hf
  refine (hdiff.inter
    (Real.OMinimalStructure.IsDefinable.const_le_coord D_exp 0 (Fin.last n))).exists_snoc.of_eq
    (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and, Fin.init_snoc,
    Fin.snoc_last]
  exact ⟨fun ⟨t, ht, h0⟩ ↦ by linarith, fun hle ↦ ⟨g x - f x, rfl, sub_nonneg.mpr hle⟩⟩

private lemma isDefinable_eq_of_isDefinableFun {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : D_exp.IsDefinableFun Set.univ f) (hg : D_exp.IsDefinableFun Set.univ g) :
    D_exp.IsDefinable {x : Fin n → ℝ | f x = g x} :=
  ((isDefinable_le_of_isDefinableFun hf hg).inter
    (isDefinable_le_of_isDefinableFun hg hf)).of_eq (by ext x; simp [le_antisymm_iff])

private lemma isDefinableFun_regObj {m n : ℕ} {p : ℝ} (hp : 0 < p) (t : ℝ)
    (A : Hypermatrix m (Fin n) ℝ) (q : Fin n → ℝ) :
    D_exp.IsDefinableFun (Set.univ : Set (Fin n → ℝ)) (regObj p t A q) := by
  have huniv : D_exp.IsDefinable (Set.univ : Set (Fin n → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D_exp n
  have htcp : ∀ i : Fin n, D_exp.IsDefinableFun Set.univ (fun u : Fin n → ℝ ↦ tcpMap A q u i) := by
    intro i
    have htm : D_exp.IsDefinableFun Set.univ
        (fun u : Fin n → ℝ ↦ Complementarity.tensorMulVec A u i) := by
      cases m with
      | zero =>
        have h0 : (fun u : Fin n → ℝ ↦ Complementarity.tensorMulVec A u i) = fun _ ↦ 0 := by
          ext u; simp [Complementarity.tensorMulVec_zero_order]
        rw [h0]
        exact Real.OMinimalStructure.IsDefinableFun.const huniv 0
      | succ r =>
        have hmul : (fun u : Fin n → ℝ ↦ Complementarity.tensorMulVec A u i) =
            fun u ↦ ∑ α : Fin r → Fin n, A (Fin.cons i α) * ∏ j : Fin r, u (α j) := by
          ext u
          rw [Complementarity.tensorMulVec_apply (Nat.succ_pos r)]
          simp only [Fin.cast_refl, Function.comp_id]
          rfl
        rw [hmul]
        refine isDefinableFun_finset_sum Finset.univ huniv fun α _ ↦ ?_
        refine (Real.OMinimalStructure.IsDefinableFun.const huniv (A (Fin.cons i α))).mul ?_
        exact isDefinableFun_finset_prod Finset.univ huniv fun j _ ↦
          Real.OMinimalStructure.IsDefinableFun.proj huniv (α j)
    exact htm.add (Real.OMinimalStructure.IsDefinableFun.const huniv (q i))
  have hpsi : D_exp.IsDefinableFun Set.univ (psiFB A q) := by
    have hdef : psiFB A q = fun u : Fin n → ℝ ↦
        (1 / 2 : ℝ) * ∑ i : Fin n,
          Complementarity.fischerBurmeister (u i) (tcpMap A q u i) ^ 2 :=
      funext (psiFB_def A q)
    rw [hdef]
    refine (Real.OMinimalStructure.IsDefinableFun.const huniv (1 / 2 : ℝ)).mul ?_
    refine isDefinableFun_finset_sum Finset.univ huniv fun i _ ↦ ?_
    have hui : D_exp.IsDefinableFun Set.univ (fun u : Fin n → ℝ ↦ u i) :=
      Real.OMinimalStructure.IsDefinableFun.proj huniv i
    have hfb : D_exp.IsDefinableFun Set.univ
        (fun u : Fin n → ℝ ↦ Complementarity.fischerBurmeister (u i) (tcpMap A q u i)) := by
      have hfb_eq :
          (fun u : Fin n → ℝ ↦ Complementarity.fischerBurmeister (u i) (tcpMap A q u i)) =
            fun u ↦ Real.sqrt (u i * u i + tcpMap A q u i * tcpMap A q u i) -
              (u i + tcpMap A q u i) := by
        ext u
        rw [Complementarity.fischerBurmeister_def, sq, sq]
      rw [hfb_eq]
      refine (isDefinableFun_sqrt ((hui.mul hui).add ((htcp i).mul (htcp i))) fun u _ ↦ ?_).sub
        (hui.add (htcp i))
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    simpa only [sq] using hfb.mul hfb
  have hlp : D_exp.IsDefinableFun Set.univ (lpPowNorm p : (Fin n → ℝ) → ℝ) :=
    isDefinableFun_finset_sum Finset.univ huniv fun i _ ↦
      isDefinableFun_abs_rpow hp (Real.OMinimalStructure.IsDefinableFun.proj huniv i)
  exact hpsi.add ((Real.OMinimalStructure.IsDefinableFun.const huniv t).mul hlp)

private lemma isDefinable_localMinimizerSet {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : D_exp.IsDefinableFun Set.univ f) :
    D_exp.IsDefinable {u : Fin n → ℝ | IsLocalMinimizer f u} := by
  have huniv : D_exp.IsDefinable (Set.univ : Set (Fin ((n + 1) + n) → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D_exp ((n + 1) + n)
  let projU : (Fin ((n + 1) + n) → ℝ) → (Fin n → ℝ) :=
    fun w i ↦ w (Fin.castAdd n i.castSucc)
  let projV : (Fin ((n + 1) + n) → ℝ) → (Fin n → ℝ) :=
    fun w i ↦ w (Fin.natAdd (n + 1) i)
  let projD : (Fin ((n + 1) + n) → ℝ) → ℝ :=
    fun w ↦ w (Fin.castAdd n (Fin.last n))
  have hU_map : D_exp.IsDefinableMap Set.univ projU :=
    ⟨huniv, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj huniv _⟩
  have hV_map : D_exp.IsDefinableMap Set.univ projV :=
    ⟨huniv, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj huniv _⟩
  have hD_fun : D_exp.IsDefinableFun Set.univ projD :=
    Real.OMinimalStructure.IsDefinableFun.proj huniv _
  have hfU : D_exp.IsDefinableFun Set.univ (f ∘ projU) := hf.comp_map hU_map (fun _ _ ↦ trivial)
  have hfV : D_exp.IsDefinableFun Set.univ (f ∘ projV) := hf.comp_map hV_map (fun _ _ ↦ trivial)
  have hbox : D_exp.IsDefinable {w : Fin ((n + 1) + n) → ℝ | ∀ i : Fin n,
      |projV w i - projU w i| ≤ projD w} := by
    refine (isDefinable_iInter_fin fun i : Fin n ↦
      isDefinable_le_of_isDefinableFun ((hV_map.2 i).sub (hU_map.2 i)).abs hD_fun).of_eq ?_
    ext w
    simp
  have hle : D_exp.IsDefinable {w : Fin ((n + 1) + n) → ℝ | f (projU w) ≤ f (projV w)} :=
    isDefinable_le_of_isDefinableFun hfU hfV
  have himp : D_exp.IsDefinable {w : Fin ((n + 1) + n) → ℝ |
      (∀ i : Fin n, |projV w i - projU w i| ≤ projD w) → f (projU w) ≤ f (projV w)} :=
    (hbox.compl.union hle).of_eq (by ext w; simp [imp_iff_not_or])
  have hall := isDefinable_forall_append himp
  have hpos : D_exp.IsDefinable {z : Fin (n + 1) → ℝ | 0 < z (Fin.last n)} :=
    Real.OMinimalStructure.IsDefinable.const_lt_coord D_exp 0 (Fin.last n)
  refine (hpos.inter hall).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.snoc_last, isLocalMinimizer_iff_exists_box]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hU_eq : projU (Fin.append (Fin.snoc u δ) v) = u := by
    ext i; simp [projU, Fin.append_left]
  have hV_eq : projV (Fin.append (Fin.snoc u δ) v) = v := by
    ext i; simp [projV, Fin.append_right]
  have hD_eq : projD (Fin.append (Fin.snoc u δ) v) = δ := by
    simp [projD, Fin.append_left]
  simp only [hU_eq, hV_eq, hD_eq]

/-! ### Algebraic Compactification `Φ : ℝ^n → (-1, 1)^n` and Curve Selection -/

private noncomputable def squash1 (x : ℝ) : ℝ :=
  x / Real.sqrt (1 + x ^ 2)

private noncomputable def unsquash1 (y : ℝ) : ℝ :=
  y / Real.sqrt (1 - y ^ 2)

private lemma abs_squash1_lt_one (x : ℝ) : |squash1 x| < 1 := by
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [squash1, abs_div, abs_of_pos hpos, div_lt_one hpos]
  calc
    |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ < Real.sqrt (1 + x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma unsquash1_squash1 (x : ℝ) : unsquash1 (squash1 x) = x := by
  have hden_pos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hden_pos
  have h1sub : 1 - squash1 x ^ 2 = 1 / (1 + x ^ 2) := by
    rw [squash1, div_pow, Real.sq_sqrt hden_pos.le]
    field_simp [hden_pos.ne']
    ring
  rw [unsquash1, h1sub, Real.sqrt_div zero_le_one, Real.sqrt_one, squash1,
    div_div_div_cancel_right₀ hsqrt_pos.ne', div_one]

private lemma lt_abs_unsquash1 {R y : ℝ} (hR : 0 < R) (hy1 : |y| < 1)
    (hgt : squash1 R < |y|) :
    R < |unsquash1 y| := by
  have h1y_pos : 0 < 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    linarith
  have hRden_pos : 0 < 1 + R ^ 2 := by positivity
  have hR_nonneg : 0 ≤ squash1 R := div_nonneg hR.le (Real.sqrt_nonneg _)
  have hsq_gt : R ^ 2 / (1 + R ^ 2) < y ^ 2 := by
    have h1 : squash1 R ^ 2 < |y| ^ 2 := sq_lt_sq' (by linarith) hgt
    rw [sq_abs, squash1, div_pow, Real.sq_sqrt hRden_pos.le] at h1
    exact h1
  have hsq_unsquash : R ^ 2 < |unsquash1 y| ^ 2 := by
    rw [sq_abs, unsquash1, div_pow, Real.sq_sqrt h1y_pos.le, lt_div_iff₀ h1y_pos]
    have h2 : R ^ 2 < y ^ 2 * (1 + R ^ 2) := (div_lt_iff₀ hRden_pos).mp hsq_gt
    nlinarith
  nlinarith [abs_nonneg (unsquash1 y)]

private lemma one_sub_inv_le_sq_squash1 {x r : ℝ} (hr : 0 ≤ r) (hxr : r ≤ |x|) :
    1 - 1 / (1 + r ^ 2) ≤ squash1 x ^ 2 := by
  have hrx : r ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact sq_le_sq' (by linarith) hxr
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have h2 : 0 < 1 + x ^ 2 := by positivity
  rw [squash1, div_pow, Real.sq_sqrt h2.le]
  have h_eq : x ^ 2 / (1 + x ^ 2) = 1 - 1 / (1 + x ^ 2) := by
    field_simp [h2.ne']
    ring
  have h_div : 1 / (1 + x ^ 2) ≤ 1 / (1 + r ^ 2) :=
    one_div_le_one_div_of_le h1 (by linarith)
  linarith

private lemma isDefinableFun_squash1 :
    D_exp.IsDefinableFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ squash1 (x 0)) := by
  have huniv : D_exp.IsDefinable (Set.univ : Set (Fin 1 → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D_exp 1
  have hx : D_exp.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ x 0) :=
    Real.OMinimalStructure.IsDefinableFun.proj huniv 0
  have hden : D_exp.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.sqrt (1 + x 0 * x 0)) :=
    isDefinableFun_sqrt ((Real.OMinimalStructure.IsDefinableFun.const huniv 1).add (hx.mul hx))
      (fun x _ ↦ add_nonneg zero_le_one (mul_self_nonneg _))
  refine (hx.div hden fun x _ ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _))).ne').congr
    fun x _ ↦ ?_
  simp [squash1, sq]

private lemma isDefinable_image_squash {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : D_exp.IsDefinable S) :
    D_exp.IsDefinable ((fun u : Fin n → ℝ ↦ fun i : Fin n ↦ squash1 (u i)) '' S) := by
  have huniv : D_exp.IsDefinable (Set.univ : Set (Fin (n + n) → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D_exp (n + n)
  have hS' : D_exp.IsDefinable {w : Fin (n + n) → ℝ | (fun i : Fin n ↦ w (Fin.natAdd n i)) ∈ S} :=
    hS.preimage_coord (Fin.natAdd n)
  have heq : D_exp.IsDefinable {w : Fin (n + n) → ℝ | ∀ i : Fin n,
      squash1 (w (Fin.natAdd n i)) = w (Fin.castAdd n i)} := by
    refine (isDefinable_iInter_fin fun i : Fin n ↦ isDefinable_eq_of_isDefinableFun
      (isDefinableFun_comp1 isDefinableFun_squash1
        (Real.OMinimalStructure.IsDefinableFun.proj huniv (Fin.natAdd n i)) (fun _ _ ↦ trivial))
      (Real.OMinimalStructure.IsDefinableFun.proj huniv (Fin.castAdd n i))).of_eq ?_
    ext w
    simp
  refine (hS'.inter heq).exists_append.of_eq (Set.ext fun y ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨u, huS, huEq⟩
    refine ⟨u, ?_, funext fun i ↦ ?_⟩
    · simpa only [Fin.append_right] using huS
    · have h1 := huEq i
      rw [Fin.append_right, Fin.append_left] at h1
      exact h1
  · rintro ⟨u, huS, rfl⟩
    refine ⟨u, by simpa only [Fin.append_right] using huS, fun i ↦ ?_⟩
    rw [Fin.append_right, Fin.append_left]

private lemma empty_definableFun_add_lang (D : Real.OMinimalStructure) :
    (∅ : Set ℝ).DefinableFun D.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  rw [Set.empty_definableFun_iff]
  have hrel : D.IsDefinable {z : Fin 3 → ℝ | z 0 + z 1 = z 2} :=
    (Real.OMinimalStructure.IsDefinable.poly_zero D (X 0 + X 1 - X 2)).of_eq
      (by ext z; simp [sub_eq_zero])
  let R : D.lang.Relations 3 := ⟨{z : Fin 3 → ℝ | z 0 + z 1 = z 2}, hrel⟩
  refine ⟨FirstOrder.Language.Relations.formula R
      ![FirstOrder.Language.Term.var (some 0),
        FirstOrder.Language.Term.var (some 1),
        FirstOrder.Language.Term.var none],
    Set.ext fun w ↦ ?_⟩
  change w ∈ Function.tupleGraph (fun v : Fin 2 → ℝ ↦ v 0 + v 1) ↔
    (![w (some 0), w (some 1), w none] : Fin 3 → ℝ) ∈ R.1
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, R, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rfl

private lemma exists_coord_bound_regLocalMinimizer_fin {m n : ℕ} {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (A : Hypermatrix m (Fin n) ℝ) (q : Fin n → ℝ) :
    ∃ M : ℝ, ∀ u : Fin n → ℝ, IsLocalMinimizer (regObj p t A q) u → ∀ i : Fin n, |u i| ≤ M := by
  by_contra hunb
  push Not at hunb
  choose u hu_loc idx hidx using fun k : ℕ ↦ hunb (k : ℝ)
  let Phi : (Fin n → ℝ) → (Fin n → ℝ) := fun v i ↦ squash1 (v i)
  let Psi : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ unsquash1 (y i)
  let S_loc : Set (Fin n → ℝ) := {v | IsLocalMinimizer (regObj p t A q) v}
  let X : Set (Fin n → ℝ) := Phi '' S_loc
  let K₁ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  have hK₁_compact : IsCompact K₁ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hy_mem_X : ∀ k : ℕ, Phi (u k) ∈ X := fun k ↦ ⟨u k, hu_loc k, rfl⟩
  have hy_mem_K₁ : ∀ k : ℕ, Phi (u k) ∈ K₁ := fun k ↦
    Set.mem_univ_pi.mpr fun i ↦ abs_le.mp (abs_squash1_lt_one (u k i)).le
  obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := hK₁_compact.tendsto_subseq hy_mem_K₁
  have hx₀_cl : x₀ ∈ closure X :=
    mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ hy_mem_X (φ k))
  have hnorm_sq : (1 : ℝ) ≤ ‖x₀‖ ^ 2 := by
    have hlim_sq : Tendsto (fun k : ℕ ↦ ‖Phi (u (φ k))‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) :=
      (hφ_lim.norm).pow 2
    have hlim_lb : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto hlim_lb hlim_sq (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
    have hcoord : 1 - 1 / (1 + (k : ℝ) ^ 2) ≤ squash1 (u (φ k) (idx (φ k))) ^ 2 :=
      one_sub_inv_le_sq_squash1 (Nat.cast_nonneg k) (hk_le.trans (hidx (φ k)).le)
    have hcoord_norm : |squash1 (u (φ k) (idx (φ k)))| ≤ ‖Phi (u (φ k))‖ :=
      norm_le_pi_norm (Phi (u (φ k))) (idx (φ k))
    have hsq_le : squash1 (u (φ k) (idx (φ k))) ^ 2 ≤ ‖Phi (u (φ k))‖ ^ 2 := by
      rw [← sq_abs (squash1 _)]
      exact sq_le_sq' (by linarith [abs_nonneg (squash1 (u (φ k) (idx (φ k))))]) hcoord_norm
    have hden_le : (k : ℝ) + 1 ≤ 1 + (k : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        cases k with
        | zero => simp
        | succ m =>
          have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      linarith
    have hdiv_le : 1 / (1 + (k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    linarith
  have hnorm_ge_one : (1 : ℝ) ≤ ‖x₀‖ := by
    nlinarith [norm_nonneg x₀]
  have hex_i₀ : ∃ i₀ : Fin n, (1 : ℝ) ≤ |x₀ i₀| := by
    by_contra hall
    push Not at hall
    have hlt : ‖x₀‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hall
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hx₀_not_X : x₀ ∉ X := by
    rintro ⟨v, _, hv⟩
    have hlt : |x₀ i₀| < 1 := by
      rw [← hv]
      exact abs_squash1_lt_one (v i₀)
    linarith
  have hX_def : D_exp.IsDefinable X :=
    isDefinable_image_squash (isDefinable_localMinimizerSet (isDefinableFun_regObj hp t A q))
  have hX_lang : (Set.univ : Set ℝ).Definable D_exp.lang X :=
    Real.OMinimalStructure.definable_lang_iff.mpr hX_def
  obtain ⟨δ, γ, hδ_pos, _, hγ_cont, hγ_X, hγ_lim⟩ :=
    FirstOrder.Language.exists_continuousOn_definable_curve_selection
      (empty_definableFun_add_lang D_exp) (fun z ↦ ⟨z / 2, add_halves z⟩) hX_lang
      ⟨hx₀_cl, hx₀_not_X⟩
  let η : ℝ → (Fin n → ℝ) := fun s ↦ Psi (γ s)
  have hγ_lt_one : ∀ s ∈ Set.Ioo 0 δ, ∀ i : Fin n, |γ s i| < 1 := by
    intro s hs i
    obtain ⟨v, _, hv⟩ := hγ_X s hs
    rw [← hv]
    exact abs_squash1_lt_one (v i)
  have hη_mem : ∀ s ∈ Set.Ioo 0 δ, η s ∈ S_loc := by
    intro s hs
    obtain ⟨v, hvS, hv⟩ := hγ_X s hs
    have hEq : η s = v := funext fun i ↦ by
      change unsquash1 (γ s i) = v i
      rw [← hv]
      exact unsquash1_squash1 (v i)
    rwa [hEq]
  have hη_cont : ContinuousOn η (Set.Ioo 0 δ) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hγi : ContinuousOn (fun s ↦ γ s i) (Set.Ioo 0 δ) :=
      (continuous_apply i).comp_continuousOn hγ_cont
    refine hγi.div ((continuousOn_const.sub (hγi.pow 2)).sqrt) fun s hs ↦ ?_
    have hlt : γ s i ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (γ s i), hγ_lt_one s hs i]
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  let g : ℝ → ℝ := fun s ↦ regObj p t A q (η s)
  have hg_cont : ContinuousOn g (Set.Ioo 0 δ) :=
    (continuous_regObj hp t A q).comp_continuousOn hη_cont
  have hg_loc : ∀ s ∈ Set.Ioo 0 δ, IsLocalMin g s := by
    intro s hs
    exact (hη_mem s hs).comp_continuous (hη_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hs₀ : δ / 2 ∈ Set.Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  set c : ℝ := g (δ / 2)
  have hc : 0 ≤ c := regObj_nonneg p ht.le A q (η (δ / 2))
  let R : ℝ := ((c + 1) / t) ^ ((1 : ℝ) / p)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hθ_lt : squash1 R < |x₀ i₀| := (lt_of_abs_lt (abs_squash1_lt_one R)).trans_le hi₀
  have hlim_abs : Tendsto (fun s ↦ |γ s i₀|) (𝓝[>] 0) (𝓝 |x₀ i₀|) :=
    ((continuous_abs.comp (continuous_apply i₀)).continuousAt.tendsto).comp hγ_lim
  have hev_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), squash1 R < |γ s i₀| :=
    hlim_abs.eventually (Ioi_mem_nhds hθ_lt)
  have hev_Ioo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ_pos
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  obtain ⟨s, hs_Ioo, hs_gt⟩ := (hev_Ioo.and hev_gt).exists
  have hη_gt_R : R < |η s i₀| :=
    lt_abs_unsquash1 hR_pos (hγ_lt_one s hs_Ioo i₀) hs_gt
  have hnot_box : η s ∉ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R := by
    intro hmem
    have hbd := abs_le.mpr (Set.mem_univ_pi.mp hmem i₀)
    linarith
  have hgt_c : c + 1 < g s := regObj_gt_of_not_mem_box hp ht hc A q (η s) hnot_box
  have heq_c : g s = c := eq_of_continuousOn_Ioo_of_isLocalMin hg_cont hg_loc hs_Ioo hs₀
  linarith

/-! ### Coordinate Transfer and Theorem 3.5 -/

private lemma regObj_reindex {m : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (p t : ℝ) (A : Hypermatrix m V ℝ) (q : V → ℝ) (u : V → ℝ) :
    regObj p t (fun α : Fin m → W ↦ A (e.symm ∘ α)) (q ∘ e.symm) (u ∘ e.symm) =
      regObj p t A q u := by
  let A' : Hypermatrix m W ℝ := fun α ↦ A (e.symm ∘ α)
  have htcp : ∀ i : V, tcpMap A' (q ∘ e.symm) (u ∘ e.symm) (e i) = tcpMap A q u i := by
    intro i
    simp only [tcpMap_apply, Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    cases m with
    | zero =>
      simp [Complementarity.tensorMulVec_zero_order]
    | succ r =>
      rw [Complementarity.tensorMulVec_apply (Nat.succ_pos r),
        Complementarity.tensorMulVec_apply (Nat.succ_pos r)]
      let eα : (Fin r → W) ≃ (Fin r → V) := Equiv.arrowCongr (Equiv.refl (Fin r)) e.symm
      refine Fintype.sum_equiv eα _ _ fun α ↦ ?_
      have hcons : e.symm ∘ Fin.cons (e i) α = Fin.cons i (eα α) := by
        ext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp
        · simp [eα]
      simp [A', eα, hcons]
  have hpsi : psiFB A' (q ∘ e.symm) (u ∘ e.symm) = psiFB A q u := by
    rw [psiFB_def, psiFB_def]
    congr 1
    exact (Fintype.sum_equiv e _ _ fun i ↦ by
      simp [htcp i]).symm
  have hlp : lpPowNorm p (u ∘ e.symm) = lpPowNorm p u := by
    rw [lpPowNorm_def, lpPowNorm_def]
    exact (Fintype.sum_equiv e _ _ fun i ↦ by simp).symm
  rw [regObj_def, regObj_def, hpsi, hlp]

/-- For every hypermatrix `A : Hypermatrix m V ℝ`, vector `q : V → ℝ`, and positive parameters
`p, t > 0`, the set of local minimizers of the `ℓ_p`-regularized Fischer–Burmeister merit function
`regObj p t A q` is nonempty and bounded. -/
theorem regLocalMinimizerSet_nonempty_and_bounded {m : ℕ} {V : Type*} [Fintype V]
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (A : Hypermatrix m V ℝ) (q : V → ℝ) :
    {u : V → ℝ | IsLocalMinimizer (regObj p t A q) u}.Nonempty ∧
      Bornology.IsBounded {u : V → ℝ | IsLocalMinimizer (regObj p t A q) u} := by
  refine ⟨regLocalMinimizerSet_nonempty hp ht A q, ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A' : Hypermatrix m (Fin (Fintype.card V)) ℝ := fun α ↦ A (e.symm ∘ α)
  let q' : Fin (Fintype.card V) → ℝ := q ∘ e.symm
  obtain ⟨M, hM⟩ := exists_coord_bound_regLocalMinimizer_fin hp ht A' q'
  let E : (V → ℝ) ≃ₜ (Fin (Fintype.card V) → ℝ) :=
    { toFun := fun u ↦ u ∘ e.symm
      invFun := fun w ↦ w ∘ e
      left_inv := fun u ↦ funext fun i ↦ by simp
      right_inv := fun w ↦ funext fun j ↦ by simp
      continuous_toFun := continuous_pi fun j ↦ continuous_apply (e.symm j)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i) }
  have hsub : {u : V → ℝ | IsLocalMinimizer (regObj p t A q) u} ⊆
      Set.pi Set.univ fun _ : V ↦ Set.Icc (-M) M := by
    intro u hu
    have hu' : IsLocalMinimizer (regObj p t A' q') (E u) := by
      have hcomp : regObj p t A' q' = (regObj p t A q) ∘ E.symm := by
        ext w
        have hw : (w ∘ e) ∘ e.symm = w := funext fun j ↦ by simp
        simpa [E, A', q', hw] using regObj_reindex e p t A q (E.symm w)
      rw [hcomp]
      have hloc : IsLocalMin (regObj p t A q) (E.symm (E u)) := by simpa using hu
      exact hloc.comp_continuous E.symm.continuous.continuousAt
    refine Set.mem_univ_pi.mpr fun i ↦ abs_le.mp ?_
    have hi := hM (E u) hu' (e i)
    simpa [E] using hi
  exact (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := -M) (b := M)).isBounded.subset hsub

end

end Papers.arxiv_2304_11986
