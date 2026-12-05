module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On growth error bound
   conditions with an application to heavy ball method", arXiv:2310.03947,
   https://arxiv.org/abs/2310.03947. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import Papers.arxiv_2310_03947.DesingularizingKL

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Definable Functions, $C^l$ Monotonicity Lemma, and Generalized Łojasiewicz Inequality

This module formalizes the first part of Section 3 (`main2024.tex:641-813`) of Qinian Jin,
*"On growth error bound conditions with an application to heavy ball method"*
(`arXiv:2310.03947v2`), comprising the definability definitions for extended-real-valued functions,
the $C^l$ Monotonicity Lemma, and Proposition 3.4, which
generalizes the Łojasiewicz inequality on compact definable sets to the case where one function is
lower semicontinuous.

## Main declarations

* `Papers.arxiv_2310_03947.IsDefinableERealFun`,
  `Papers.arxiv_2310_03947.isDefinableERealFun_iff_graph`,
  `Papers.arxiv_2310_03947.IsSemialgebraicERealFun`: definability and semialgebraicity of
  extended-real-valued functions `f : EuclideanSpace ℝ (Fin n) → EReal` (`main2024.tex:668-677`,
  `851-856`).
* `Papers.arxiv_2310_03947.finite_not_contDiffAt_of_isDefinableFun`,
  `Papers.arxiv_2310_03947.exists_strictMono_partition_Ioo_contDiffOn`: **Lemma 3.3**
  (`\label{OM:lem1}`, $C^l$ Monotonicity Lemma for single-variable definable functions for all
  `l : ℕ`).
* `Papers.arxiv_2310_03947.exists_desingularizing_le_of_compact_definable`,
  `isDesingularizingFun_top_of_prop3_4`: **Proposition 3.4** and bridge to `IsDesingularizingFun
  ⊤ φ`.

## Source correspondence

From `main2024.tex`, Section 3 (lines 641–813):

* Definable and semialgebraic extended-real functions (`main2024.tex:668-677`, `851-856`):
  `IsDefinableERealFun`, `isDefinableERealFun_iff_graph`, `IsSemialgebraicERealFun`.
* Lemma 3.3 (`\label{OM:lem1}`, `main2024.tex:703-707`):
  `finite_not_contDiffAt_of_isDefinableFun`, `exists_strictMono_partition_Ioo_contDiffOn`.
* Proposition 3.4 (`\label{SA.lem3}`, `main2024.tex:714-813`):
  `exists_desingularizing_le_of_compact_definable`, `isDesingularizingFun_top_of_prop3_4`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_03947

/-! ### Definable and semialgebraic extended-real functions (`main2024.tex:668-677`, `851-856`) -/

/-- An extended-real-valued function `f : EuclideanSpace ℝ (Fin n) → EReal` is *definable* in an
o-minimal structure `D` on `ℝ` (`main2024.tex:668-677`, `688-690`, `819`) if it never takes the
value `⊥` and its finite-valued restriction `x ↦ (f (WithLp.toLp 2 x)).toReal` is definable on its
effective domain `{x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤}`. -/
def IsDefinableERealFun (D : Real.OMinimalStructure) {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
    D.IsDefinableFun {x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤}
      (fun x : Fin n → ℝ ↦ (f (WithLp.toLp 2 x)).toReal)

/-- Definitional unfolding of `IsDefinableERealFun`. -/
theorem isDefinableERealFun_def (D : Real.OMinimalStructure) {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsDefinableERealFun D f =
      ((∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
        D.IsDefinableFun {x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤}
          (fun x : Fin n → ℝ ↦ (f (WithLp.toLp 2 x)).toReal)) := rfl

/-- Characterization of `IsDefinableERealFun` via the real graph `{(x, y) | f x = (y : EReal)}`
(`main2024.tex:673`, `852`). -/
theorem isDefinableERealFun_iff_graph (D : Real.OMinimalStructure) {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsDefinableERealFun D f ↔
      (∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
      D.IsDefinable {z : Fin (n + 1) → ℝ |
        f (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} := by
  rw [isDefinableERealFun_def, Real.OMinimalStructure.isDefinableFun_iff]
  refine and_congr_right fun hbot ↦ ?_
  have heq : {z : Fin (n + 1) → ℝ |
      Fin.init z ∈ {x : Fin n → ℝ | f (WithLp.toLp 2 x) ≠ ⊤} ∧
        z (Fin.last n) = (f (WithLp.toLp 2 (Fin.init z))).toReal} =
      {z : Fin (n + 1) → ℝ |
        f (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} := by
    ext z
    simp only [mem_ofPred_eq]
    have hnb := hbot (WithLp.toLp 2 (Fin.init z))
    refine ⟨fun ⟨htop, hy⟩ ↦ ?_, fun hval ↦ ?_⟩
    · rw [hy, EReal.coe_toReal htop hnb]
    · rw [hval]
      exact ⟨EReal.coe_ne_top _, (EReal.toReal_coe _).symm⟩
  rw [heq]

/-- An extended-real-valued function `f : EuclideanSpace ℝ (Fin n) → EReal` is *semialgebraic*
(`main2024.tex:851-856`) if it is definable in `Real.semialgebraicOMinimalStructure`. -/
def IsSemialgebraicERealFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  IsDefinableERealFun Real.semialgebraicOMinimalStructure f

/-- Definitional unfolding of `IsSemialgebraicERealFun`. -/
theorem isSemialgebraicERealFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsSemialgebraicERealFun f = IsDefinableERealFun Real.semialgebraicOMinimalStructure f := rfl

/-- Characterization of `IsSemialgebraicERealFun` via semialgebraicity of its finite graph. -/
@[simp, grind =]
theorem isSemialgebraicERealFun_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsSemialgebraicERealFun f ↔
      (∀ x : EuclideanSpace ℝ (Fin n), f x ≠ ⊥) ∧
      TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ |
        f (WithLp.toLp 2 (Fin.init z)) = (z (Fin.last n) : EReal)} := by
  rw [isSemialgebraicERealFun_def, isDefinableERealFun_iff_graph,
    Real.OMinimalStructure.isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff]

/-! ### Lemma 3.3: $C^l$ Monotonicity Lemma -/

private lemma fin1_cons_zero (x : Fin 1 → ℝ) : ![x 0] = x := by
  ext i; fin_cases i; rfl

/-- For every `l : ℕ`, a single-variable definable function `f : ℝ → ℝ` on an open definable set
`U ⊆ Fin 1 → ℝ` fails to be `C^l` (`ContDiffAt ℝ l f s`) at only finitely many points of `U`. -/
theorem finite_not_contDiffAt_of_isDefinableFun {D : Real.OMinimalStructure} :
    ∀ (l : ℕ) {U : Set (Fin 1 → ℝ)} {f : ℝ → ℝ}, IsOpen U →
      D.IsDefinableFun U (fun x ↦ f (x 0)) →
      {s : ℝ | ![s] ∈ U ∧ ¬ ContDiffAt ℝ l f s}.Finite
  | 0, U, f, hUo, hf => by
    have hfin0 := D.finite_not_continuousAt_of_isDefinableFun hUo hf
    let E₀ : Set ℝ := {s : ℝ | ![s] ∈ U ∧ ¬ ContinuousAt f s}
    let U₀ : Set ℝ := {s : ℝ | ![s] ∈ U} \ E₀
    have hU₀_open : IsOpen U₀ :=
      (hUo.preimage (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)).sdiff
        hfin0.isClosed
    have hf_contOn : ContinuousOn f U₀ := fun s hs ↦
      (by_contra fun hnc ↦ hs.2 ⟨hs.1, hnc⟩ : ContinuousAt f s).continuousWithinAt
    refine hfin0.subset fun s ⟨hsU, hncd⟩ ↦ by_contra fun hsE₀ ↦ hncd ?_
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨U₀, hU₀_open.mem_nhds ⟨hsU, hsE₀⟩, hf_contOn⟩
  | l + 1, U, f, hUo, hf => by
    have hfin1 := D.finite_not_differentiableAt_of_isDefinableFun hUo hf
    let E₁ : Set (Fin 1 → ℝ) := {x | x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0)}
    have hE₁_fin : E₁.Finite := by
      refine (hfin1.image (fun s : ℝ ↦ ![s])).subset fun x hx ↦ ?_
      refine ⟨x 0, ?_, fin1_cons_zero x⟩
      have hx' : x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0) := hx
      simpa only [mem_ofPred_eq, Matrix.cons_val_zero, fin1_cons_zero] using hx'
    let U₁ : Set (Fin 1 → ℝ) := U \ E₁
    have hU₁_open : IsOpen U₁ := hUo.sdiff hE₁_fin.isClosed
    have hf'_def : D.IsDefinableFun U₁ (fun x ↦ deriv f (x 0)) := by
      have hpd := Real.OMinimalStructure.IsDefinableFun.partialDeriv hUo hf 0
      have hupd : ∀ x : Fin 1 → ℝ, (fun t : ℝ ↦ f (Function.update x 0 t 0)) = f := fun _ ↦ by
        ext t; simp
      have hdom : {x : Fin 1 → ℝ | x ∈ U ∧ DifferentiableAt ℝ
          (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0)} = U₁ := by
        ext x
        change (x ∈ U ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0)) ↔
          (x ∈ U ∧ ¬ (x ∈ U ∧ ¬ DifferentiableAt ℝ f (x 0)))
        rw [hupd]; tauto
      rw [hdom] at hpd
      exact hpd.congr fun x _ ↦ by
        change deriv (fun t : ℝ ↦ f (Function.update x 0 t 0)) (x 0) = deriv f (x 0)
        congr 1
    have hfin2 := finite_not_contDiffAt_of_isDefinableFun l hU₁_open hf'_def
    refine (hfin1.union hfin2).subset fun s ⟨hsU, hnc⟩ ↦ ?_
    by_cases hd : DifferentiableAt ℝ f s
    · right
      refine ⟨⟨hsU, fun h ↦ h.2 hd⟩, fun hcd ↦ hnc ?_⟩
      let E₂ : Set ℝ := {r : ℝ | ![r] ∈ U₁ ∧ ¬ ContDiffAt ℝ l (deriv f) r}
      let V : Set ℝ := {r : ℝ | ![r] ∈ U₁} \ E₂
      have hV_open : IsOpen V :=
        (hU₁_open.preimage (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)).sdiff
          hfin2.isClosed
      have hsV : s ∈ V := ⟨⟨hsU, fun h ↦ h.2 hd⟩, fun h ↦ h.2 hcd⟩
      have hcdOn : ContDiffOn ℝ (l + 1) f V := by
        rw [contDiffOn_succ_iff_derivWithin hV_open.uniqueDiffOn]
        refine ⟨fun r hr ↦ ?_, fun h ↦ by simp at h, ?_⟩
        · have hdr : DifferentiableAt ℝ f r := by
            by_contra hnd; exact hr.1.2 ⟨hr.1.1, hnd⟩
          exact hdr.differentiableWithinAt
        · have hcdr : ∀ r ∈ V, ContDiffAt ℝ l (deriv f) r := fun r hr ↦ by
            by_contra hncr; exact hr.2 ⟨hr.1, hncr⟩
          have hcd_deriv : ContDiffOn ℝ l (deriv f) V := fun r hr ↦
            (hcdr r hr).contDiffWithinAt
          exact hcd_deriv.congr fun r hr ↦ derivWithin_of_isOpen hV_open hr
      exact hcdOn.contDiffAt (hV_open.mem_nhds hsV)
    · left; exact ⟨hsU, hd⟩

/-- **Lemma 3.3 (`\label{OM:lem1}`, `main2024.tex:703-707`, Monotonicity Lemma).**
Let `f : (a, b) → ℝ` be a definable function in `D` (`a < b`) and `l : ℕ`. Then there exist `k : ℕ`
and a strictly increasing partition `a = t 0 < t 1 < ⋯ < t (k + 1) = b` such that on every open
subinterval `Set.Ioo (t i.castSucc) (t i.succ)`, `f` is `C^l` (`ContDiffOn ℝ l f`) and either
constant, strictly increasing, or strictly decreasing (`Set.HasStrictMonotonicityRegimeOn f`). -/
theorem exists_strictMono_partition_Ioo_contDiffOn {D : Real.OMinimalStructure}
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b} (fun x ↦ f (x 0))) (l : ℕ) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ),
      StrictMono t ∧ t 0 = a ∧ t (Fin.last (k + 1)) = b ∧
      ∀ i : Fin (k + 1),
        ContDiffOn ℝ l f (Set.Ioo (t i.castSucc) (t i.succ)) ∧
        Set.HasStrictMonotonicityRegimeOn f (Set.Ioo (t i.castSucc) (t i.succ)) := by
  classical
  have hdef1 : D.lang.IsDefinable₁On Set.univ f (Set.Ioo a b) :=
    ⟨Real.OMinimalStructure.definable_lang_iff.mpr hf.definable_domain,
      Real.OMinimalStructure.definable_lang_iff.mpr (hf.of_eq <| Set.ext fun _ ↦ by
        simp only [mem_ofPred_eq, Set.mem_graphOn, Fin.init, Fin.castSucc_zero, Fin.last]
        tauto)⟩
  obtain ⟨k₀, c, hc_mono, hc0, hclast, hcover, hcells⟩ :=
    FirstOrder.Language.exists_strictMono_partition_Ioo_of_isDefinable₁On hab hdef1
  have hU_open : IsOpen {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b} :=
    isOpen_Ioo.preimage (continuous_apply 0)
  have hfin_cd := finite_not_contDiffAt_of_isDefinableFun l hU_open hf
  have hE_fin : {s : ℝ | s ∈ Set.Ioo a b ∧ ¬ ContDiffAt ℝ l f s}.Finite := by
    convert hfin_cd using 1
    ext s; simp
  let S : Finset ℝ :=
    ({a, b} : Finset ℝ) ∪ (Finset.univ.image c) ∪ hE_fin.toFinset
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ S := by intro x hx; simp [S] at hx ⊢; tauto
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  obtain ⟨k, hk_card⟩ := Nat.exists_eq_add_of_le' hcard_ge2
  let e : Fin (k + 2) ≃o S := S.orderIsoOfFin hk_card
  let t : Fin (k + 2) → ℝ := fun j ↦ (e j).1
  have ht_mono : StrictMono t := fun i j hij ↦ e.strictMono hij
  have ht_range : ∀ x ∈ S, ∃ j : Fin (k + 2), t j = x := fun x hx ↦
    ⟨e.symm ⟨x, hx⟩, by simp [t]⟩
  have ht_mem_Icc : ∀ j : Fin (k + 2), t j ∈ Set.Icc a b := by
    intro j
    have hjS : t j ∈ S := (e j).2
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Finite.mem_toFinset, mem_ofPred_eq] at hjS
    rcases hjS with ((hja | hjb) | ⟨m, hjm⟩) | ⟨hm, _⟩
    · rw [hja]; exact left_mem_Icc.2 hab.le
    · rw [hjb]; exact right_mem_Icc.2 hab.le
    · rw [← hjm]
      exact ⟨hc0 ▸ hc_mono.monotone (Fin.zero_le m),
        hclast ▸ hc_mono.monotone (Fin.le_last m)⟩
    · exact Ioo_subset_Icc_self hm
  have ht0 : t 0 = a := by
    obtain ⟨ja, hja⟩ := ht_range a haS
    exact le_antisymm (hja ▸ ht_mono.monotone (Fin.zero_le ja)) (ht_mem_Icc 0).1
  have htlast : t (Fin.last (k + 1)) = b := by
    obtain ⟨jb, hjb⟩ := ht_range b hbS
    exact le_antisymm (ht_mem_Icc (Fin.last (k + 1))).2
      (hjb ▸ ht_mono.monotone (Fin.le_last jb))
  refine ⟨k, t, ht_mono, ht0, htlast, fun i ↦ ⟨?_, ?_⟩⟩
  · refine fun s hs ↦ ?_
    have hs_ab : s ∈ Set.Ioo a b :=
      ⟨(ht0 ▸ ht_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hs.1,
        hs.2.trans_le (htlast ▸ ht_mono.monotone (Fin.le_last i.succ))⟩
    by_contra hnc
    have hnc_at : ¬ ContDiffAt ℝ l f s := fun hcd ↦ hnc hcd.contDiffWithinAt
    have hsS : s ∈ S := by
      simp only [S, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq]
      exact Or.inr ⟨hs_ab, hnc_at⟩
    obtain ⟨js, hjs⟩ := ht_range s hsS
    have hlt1 : i.castSucc < js := ht_mono.lt_iff_lt.1 (hjs ▸ hs.1)
    have hlt2 : js < i.succ := ht_mono.lt_iff_lt.1 (hjs ▸ hs.2)
    have : i.1 < js.1 ∧ js.1 < i.1 + 1 := ⟨hlt1, hlt2⟩
    omega
  · have hti_lt : t i.castSucc < t i.succ := ht_mono (Fin.castSucc_lt_succ (i := i))
    let mid : ℝ := (t i.castSucc + t i.succ) / 2
    have hmid_lo : t i.castSucc < mid := by dsimp only [mid]; linarith
    have hmid_hi : mid < t i.succ := by dsimp only [mid]; linarith
    have hmid_ab : mid ∈ Set.Ioo a b :=
      ⟨(ht0 ▸ ht_mono.monotone (Fin.zero_le i.castSucc)).trans_lt hmid_lo,
        hmid_hi.trans_le (htlast ▸ ht_mono.monotone (Fin.le_last i.succ))⟩
    rw [hcover, mem_union] at hmid_ab
    rcases hmid_ab with hmid_c | hmid_u
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmid_c
      rw [mem_singleton_iff] at hj
      have hjS : c j.succ.castSucc ∈ S := by simp [S]
      obtain ⟨m, hm⟩ := ht_range (c j.succ.castSucc) hjS
      rw [← hm] at hj
      have hlt1 : i.castSucc < m := ht_mono.lt_iff_lt.1 (hj ▸ hmid_lo)
      have hlt2 : m < i.succ := ht_mono.lt_iff_lt.1 (hj ▸ hmid_hi)
      have : i.1 < m.1 ∧ m.1 < i.1 + 1 := ⟨hlt1, hlt2⟩
      omega
    · obtain ⟨j, hj_mem⟩ := mem_iUnion.1 hmid_u
      have hsub : Set.Ioo (t i.castSucc) (t i.succ) ⊆ Set.Ioo (c j.castSucc) (c j.succ) := by
        have hcj0S : c j.castSucc ∈ S := by simp [S]
        have hcj1S : c j.succ ∈ S := by simp [S]
        obtain ⟨m₀, hm₀⟩ := ht_range (c j.castSucc) hcj0S
        obtain ⟨m₁, hm₁⟩ := ht_range (c j.succ) hcj1S
        have hm₀_lt : m₀ < i.succ := ht_mono.lt_iff_lt.1 (hm₀ ▸ hj_mem.1.trans hmid_hi)
        have hm₁_gt : i.castSucc < m₁ := ht_mono.lt_iff_lt.1 (hm₁ ▸ hmid_lo.trans hj_mem.2)
        have hm₀_le : m₀ ≤ i.castSucc := Nat.le_of_lt_succ hm₀_lt
        have hm₁_ge : i.succ ≤ m₁ := Nat.succ_le_of_lt hm₁_gt
        exact Ioo_subset_Ioo (hm₀ ▸ ht_mono.monotone hm₀_le) (hm₁ ▸ ht_mono.monotone hm₁_ge)
      rcases (hcells j).2 with ⟨C, hC⟩ | hmono | hanti
      · exact .const C fun x hx ↦ hC x (hsub hx)
      · exact .strictMonoOn (hmono.mono hsub)
      · exact .strictAntiOn (hanti.mono hsub)

/-! ### Mean-value convexity/concavity and 1D ray extraction helpers -/

private lemma concaveOn_Icc_of_antitoneOn_deriv {ε : ℝ} (_hε : 0 < ε) {μ : ℝ → ℝ}
    (hcont : ContinuousOn μ (Set.Icc 0 ε))
    (hderiv : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt μ (deriv μ t) t)
    (hanti : AntitoneOn (deriv μ) (Set.Ioo 0 ε)) :
    ConcaveOn ℝ (Set.Icc 0 ε) μ := by
  refine ⟨convex_Icc 0 ε, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsymm : ∀ u v : ℝ, u ∈ Set.Icc 0 ε → v ∈ Set.Icc 0 ε → u ≤ v →
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → α * μ u + β * μ v ≤ μ (α * u + β * v) := by
    intro u v hu hv huv α β hα hβ hαβ
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · have hlin : α * u + β * u = u := by
        calc α * u + β * u = (α + β) * u := by ring
          _ = u := by rw [hαβ, one_mul]
      have hlin2 : α * μ u + β * μ u = μ u := by
        calc α * μ u + β * μ u = (α + β) * μ u := by ring
          _ = μ u := by rw [hαβ, one_mul]
      rw [hlin, hlin2]
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          subst hα1; simp
        · set z := α * u + β * v
          have hzx : z - u = β * (v - u) := by
            calc z - u = α * u + β * v - (α + β) * u := by dsimp only [z]; rw [hαβ, one_mul]
              _ = β * (v - u) := by ring
          have hyz : v - z = α * (v - u) := by
            calc v - z = (α + β) * v - (α * u + β * v) := by dsimp only [z]; rw [hαβ, one_mul]
              _ = α * (v - u) := by ring
          have huz_lt : u < z := by linarith [show 0 < β * (v - u) by positivity]
          have hzv_lt : z < v := by linarith [show 0 < α * (v - u) by positivity]
          have hcont1 : ContinuousOn μ (Set.Icc u z) :=
            hcont.mono (Icc_subset_Icc hu.1 (hzv_lt.le.trans hv.2))
          have hder1 : ∀ t ∈ Set.Ioo u z, HasDerivAt μ (deriv μ t) t := fun t ht ↦
            hderiv t ⟨hu.1.trans_lt ht.1, ht.2.trans_le (hzv_lt.le.trans hv.2)⟩
          obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) huz_lt hcont1 hder1
          have hcont2 : ContinuousOn μ (Set.Icc z v) :=
            hcont.mono (Icc_subset_Icc (hu.1.trans huz_lt.le) hv.2)
          have hder2 : ∀ t ∈ Set.Ioo z v, HasDerivAt μ (deriv μ t) t := fun t ht ↦
            hderiv t ⟨(hu.1.trans huz_lt.le).trans_lt ht.1, ht.2.trans_le hv.2⟩
          obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) hzv_lt hcont2 hder2
          have hc₁_ioo : c₁ ∈ Set.Ioo 0 ε :=
            ⟨hu.1.trans_lt hc₁.1, hc₁.2.trans_le (hzv_lt.le.trans hv.2)⟩
          have hc₂_ioo : c₂ ∈ Set.Ioo 0 ε :=
            ⟨(hu.1.trans huz_lt.le).trans_lt hc₂.1, hc₂.2.trans_le hv.2⟩
          have hder_le : deriv μ c₂ ≤ deriv μ c₁ := hanti hc₁_ioo hc₂_ioo (hc₁.2.trans hc₂.1).le
          rw [hslope1, hslope2, div_le_div_iff₀ (sub_pos.2 hzv_lt) (sub_pos.2 huz_lt)] at hder_le
          rw [hzx, hyz] at hder_le
          have hfac :
              ((μ v - μ z) * (β * (v - u)) ≤ (μ z - μ u) * (α * (v - u))) ↔
                (v - u) * ((μ v - μ z) * β) ≤ (v - u) * ((μ z - μ u) * α) := by
            constructor <;> intro h <;> linarith
          have hcancel : (μ v - μ z) * β ≤ (μ z - μ u) * α :=
            le_of_mul_le_mul_left (hfac.1 hder_le) (sub_pos.2 huv_lt)
          linarith [show (α + β) * μ z = μ z by rw [hαβ, one_mul]]
  rcases le_total x y with hxy | hyx
  · exact hsymm x y hx hy hxy a b ha hb hab
  · have h := hsymm y x hy hx hyx b a hb ha (by linarith)
    simpa only [smul_eq_mul, add_comm] using h

private lemma convexOn_Icc_of_monotoneOn_deriv {ε : ℝ} (hε : 0 < ε) {μ : ℝ → ℝ}
    (hcont : ContinuousOn μ (Set.Icc 0 ε))
    (hderiv : ∀ t ∈ Set.Ioo 0 ε, HasDerivAt μ (deriv μ t) t)
    (hmono : MonotoneOn (deriv μ) (Set.Ioo 0 ε)) :
    ConvexOn ℝ (Set.Icc 0 ε) μ := by
  have hconc := concaveOn_Icc_of_antitoneOn_deriv hε hcont.neg
    (fun t ht ↦ by
      have h1 := (hderiv t ht).neg
      have h2 : deriv (fun s ↦ -μ s) t = -deriv μ t := deriv.neg
      change HasDerivAt (fun s ↦ -μ s) (deriv (fun s ↦ -μ s) t) t
      rwa [h2])
    (fun s hs t ht hst ↦ by
      simp only [deriv.neg]
      exact neg_le_neg (hmono hs ht hst))
  exact neg_concaveOn_iff.1 hconc

private lemma concaveOn_Ici_of_antitoneOn_deriv {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hanti : AntitoneOn f' (Set.Ioi 0)) :
    ConcaveOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsymm : ∀ u v : ℝ, (0 : ℝ) ≤ u → (0 : ℝ) ≤ v → u ≤ v →
      ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = 1 → α * f u + β * f v ≤ f (α * u + β * v) := by
    intro u v hu hv huv α β hα hβ hαβ
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · have hlin : α * u + β * u = u := by
        calc α * u + β * u = (α + β) * u := by ring
          _ = u := by rw [hαβ, one_mul]
      have hlin2 : α * f u + β * f u = f u := by
        calc α * f u + β * f u = (α + β) * f u := by ring
          _ = f u := by rw [hαβ, one_mul]
      rw [hlin, hlin2]
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simp
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          subst hα1; simp
        · set z := α * u + β * v
          have hzx : z - u = β * (v - u) := by
            calc z - u = α * u + β * v - (α + β) * u := by dsimp only [z]; rw [hαβ, one_mul]
              _ = β * (v - u) := by ring
          have hyz : v - z = α * (v - u) := by
            calc v - z = (α + β) * v - (α * u + β * v) := by dsimp only [z]; rw [hαβ, one_mul]
              _ = α * (v - u) := by ring
          have huz_lt : u < z := by linarith [show 0 < β * (v - u) by positivity]
          have hzv_lt : z < v := by linarith [show 0 < α * (v - u) by positivity]
          have hcont1 : ContinuousOn f (Set.Icc u z) :=
            hcont.mono (Icc_subset_Ici_iff (le_of_lt huz_lt) |>.2 hu)
          have hder1 : ∀ t ∈ Set.Ioo u z, HasDerivAt f (f' t) t := fun t ht ↦
            hderiv t (hu.trans_lt ht.1)
          obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope f f' huz_lt hcont1 hder1
          have hcont2 : ContinuousOn f (Set.Icc z v) :=
            hcont.mono (Icc_subset_Ici_iff (le_of_lt hzv_lt) |>.2 (hu.trans huz_lt.le))
          have hder2 : ∀ t ∈ Set.Ioo z v, HasDerivAt f (f' t) t := fun t ht ↦
            hderiv t ((hu.trans huz_lt.le).trans_lt ht.1)
          obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hzv_lt hcont2 hder2
          have hder_le : f' c₂ ≤ f' c₁ :=
            hanti (hu.trans_lt hc₁.1) ((hu.trans huz_lt.le).trans_lt hc₂.1) (hc₁.2.trans hc₂.1).le
          rw [hslope1, hslope2, div_le_div_iff₀ (sub_pos.2 hzv_lt) (sub_pos.2 huz_lt)] at hder_le
          rw [hzx, hyz] at hder_le
          have hfac :
              ((f v - f z) * (β * (v - u)) ≤ (f z - f u) * (α * (v - u))) ↔
                (v - u) * ((f v - f z) * β) ≤ (v - u) * ((f z - f u) * α) := by
            constructor <;> intro h <;> linarith
          have hcancel : (f v - f z) * β ≤ (f z - f u) * α :=
            le_of_mul_le_mul_left (hfac.1 hder_le) (sub_pos.2 huv_lt)
          linarith [show (α + β) * f z = f z by rw [hαβ, one_mul]]
  rcases le_total x y with hxy | hyx
  · exact hsymm x y hx hy hxy a b ha hb hab
  · have h := hsymm y x hy hx hyx b a hb ha (by linarith)
    simpa only [smul_eq_mul, add_comm] using h

private lemma exists_Icc_zero_subset_of_not_isolated {I : Set ℝ}
    (hI : I.IsFiniteUnionOfPointsAndIntervals) (hI_nn : I ⊆ Set.Ici 0) (h0 : (0 : ℝ) ∈ I)
    (hnot_iso : ¬ ∃ ε > (0 : ℝ), ∀ t ∈ I, t ≠ 0 → ε ≤ t) :
    ∃ T > (0 : ℝ), Set.Icc 0 T ⊆ I := by
  classical
  have hI_pos : (I \ {0}).IsFiniteUnionOfPointsAndIntervals :=
    hI.sdiff (Set.IsFiniteUnionOfPointsAndIntervals.singleton 0)
  obtain ⟨P, ℐ, hP_fin, hℐ_fin, hℐ_open, hI_pos_eq⟩ := hI_pos
  let Ppos : Finset ℝ := hP_fin.toFinset.filter (fun p ↦ 0 < p)
  let δ₀ : ℝ := if h : Ppos.Nonempty then min 1 (Ppos.min' h) else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      have hmem := Finset.min'_mem Ppos h
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    · exact zero_lt_one
  have hnot_iso' : ∀ ε > (0 : ℝ), ∃ t ∈ I \ {0}, t < ε := by
    intro ε hε
    by_contra! hall
    exact hnot_iso ⟨ε, hε, fun t ht ht0 ↦ hall t ⟨ht, ht0⟩⟩
  let 𝒥 : Finset (Set ℝ) := hℐ_fin.toFinset
  let 𝒥₀ : Finset (Set ℝ) := 𝒥.filter (fun J ↦ ∀ ε > (0 : ℝ), ∃ t ∈ J, t < ε)
  have h𝒥₀_ne : 𝒥₀.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hex_eps : ∀ J ∈ 𝒥, ∃ ε > (0 : ℝ), ∀ t ∈ J, ε ≤ t := by
      intro J hJ
      have hnot_in : J ∉ 𝒥₀ := by simp [hnone]
      simp only [𝒥₀, Finset.mem_filter, hJ, true_and, not_forall, not_exists, not_and,
        not_lt] at hnot_in
      obtain ⟨ε, hε, hle⟩ := hnot_in
      exact ⟨ε, hε, hle⟩
    have hex_min : ∃ ε_min > (0 : ℝ), ε_min ≤ δ₀ ∧
        ∀ J ∈ 𝒥, ∃ ε > (0 : ℝ), (∀ t ∈ J, ε ≤ t) ∧ ε_min ≤ ε := by
      generalize 𝒥 = 𝒥_gen at hex_eps ⊢
      induction 𝒥_gen using Finset.induction_on with
      | empty => exact ⟨δ₀, hδ₀_pos, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | @insert J 𝒥' hJ_not ih =>
        obtain ⟨εJ, hεJ_pos, hεJ_le⟩ := hex_eps J (Finset.mem_insert_self J 𝒥')
        obtain ⟨ε', hε'_pos, hε'_δ, hε'_all⟩ :=
          ih (fun K hK ↦ hex_eps K (Finset.mem_insert_of_mem hK))
        refine ⟨min ε' εJ, lt_min hε'_pos hεJ_pos, (min_le_left _ _).trans hε'_δ, fun K hK ↦ ?_⟩
        rcases Finset.mem_insert.1 hK with rfl | hK'
        · exact ⟨εJ, hεJ_pos, hεJ_le, min_le_right _ _⟩
        · obtain ⟨εK, hεK_pos, hεK_le, hmin_le⟩ := hε'_all K hK'
          exact ⟨εK, hεK_pos, hεK_le, (min_le_left _ _).trans hmin_le⟩
    obtain ⟨ε_min, hε_pos, hε_le_δ₀, hε_all⟩ := hex_min
    obtain ⟨t, ht_mem, ht_lt⟩ := hnot_iso' ε_min hε_pos
    have ht_not_P : t ∉ P := by
      intro htP
      have ht_pos : 0 < t := lt_of_le_of_ne (hI_nn ht_mem.1) (Ne.symm ht_mem.2)
      have ht_in : t ∈ Ppos := by
        simp only [Ppos, Finset.mem_filter, Finite.mem_toFinset]
        exact ⟨htP, ht_pos⟩
      have hmin_le : Ppos.min' ⟨t, ht_in⟩ ≤ t := Finset.min'_le Ppos t ht_in
      have hδ_le : δ₀ ≤ t := by
        dsimp only [δ₀]
        rw [dite_eq_left ⟨t, ht_in⟩]
        exact (min_le_right _ _).trans hmin_le
      linarith [ht_lt.trans_le hε_le_δ₀]
    rw [hI_pos_eq, mem_union, mem_sUnion] at ht_mem
    rcases ht_mem with htP | ⟨J, hJ_ℐ, htJ⟩
    · exact ht_not_P htP
    · have hJ_in : J ∈ 𝒥 := hℐ_fin.mem_toFinset.2 hJ_ℐ
      obtain ⟨εJ, _, hεJ_le, hmin_le⟩ := hε_all J hJ_in
      linarith [hmin_le, hεJ_le t htJ]
  obtain ⟨J, hJ₀⟩ := h𝒥₀_ne
  rw [Finset.mem_filter] at hJ₀
  obtain ⟨hJ_in, hJ_near⟩ := hJ₀
  have hJ_ℐ : J ∈ ℐ := hℐ_fin.mem_toFinset.1 hJ_in
  have hJ_sub_I : J ⊆ I := fun x hx ↦ by
    have hx_pos : x ∈ I \ {0} := by
      rw [hI_pos_eq]
      exact Or.inr ⟨J, hJ_ℐ, hx⟩
    exact hx_pos.1
  have hJ_sub_Ioi : J ⊆ Set.Ioi 0 := fun x hx ↦ by
    have hx_pos : x ∈ I \ {0} := by
      rw [hI_pos_eq]
      exact Or.inr ⟨J, hJ_ℐ, hx⟩
    exact lt_of_le_of_ne (hI_nn hx_pos.1) (Ne.symm hx_pos.2)
  rcases hℐ_open J hJ_ℐ with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨_, ht, _⟩ := hJ_near 1 zero_lt_one
    exact False.elim ht
  · have : (-1 : ℝ) ∈ Set.Ioi 0 := hJ_sub_Ioi (mem_univ _)
    norm_num at this
  · obtain ⟨t, htJ, _⟩ := hJ_near 1 zero_lt_one
    have ht_nn : 0 ≤ t := hI_nn (hJ_sub_I htJ)
    have htm1 : t - 1 ∈ Set.Ioi (0 : ℝ) := hJ_sub_Ioi (by simp; linarith [show t < b from htJ])
    linarith [show (0 : ℝ) < t - 1 from htm1]
  · have ha_le0 : a ≤ 0 := by
      by_contra! ha_pos
      obtain ⟨t, htJ, hta⟩ := hJ_near a ha_pos
      exact lt_irrefl a (htJ.trans hta)
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact h0
    · exact hJ_sub_I (ha_le0.trans_lt hx_pos)
  · have ha_le0 : a ≤ 0 := by
      by_contra! ha_pos
      obtain ⟨t, htJ, hta⟩ := hJ_near a ha_pos
      exact lt_irrefl a (htJ.1.trans hta)
    obtain ⟨t, htJ, _⟩ := hJ_near 1 zero_lt_one
    have hb_pos : 0 < b := (hI_nn (hJ_sub_I htJ)).trans_lt htJ.2
    refine ⟨b / 2, half_pos hb_pos, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact h0
    · exact hJ_sub_I ⟨ha_le0.trans_lt hx_pos, hx.2.trans_lt (half_lt_self hb_pos)⟩

private lemma exists_isMinOn_of_isCompact_lowerSemicontinuousOn {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hne : K.Nonempty) {h : α → EReal}
    (hlsc : LowerSemicontinuousOn h K) (hex_lt_top : ∃ x ∈ K, h x < ⊤) :
    ∃ xMin ∈ K, IsMinOn h K xMin := by
  classical
  by_contra! hno_min
  let m : EReal := sInf (h '' K)
  have hm_lt_top : m < ⊤ := by
    obtain ⟨x₀, hx₀K, hx₀_top⟩ := hex_lt_top
    exact (sInf_le (Set.mem_image_of_mem h hx₀K)).trans_lt hx₀_top
  have hm_lt : ∀ x ∈ K, m < h x := by
    intro x hx
    have hle : m ≤ h x := sInf_le (Set.mem_image_of_mem h hx)
    refine lt_of_le_of_ne hle fun heq ↦ hno_min x hx fun z hz ↦ ?_
    rw [← heq]
    exact sInf_le (Set.mem_image_of_mem h hz)
  have hex_open : ∀ x ∈ K, ∃ (y : EReal) (U : Set α),
      m < y ∧ IsOpen U ∧ x ∈ U ∧ ∀ z ∈ K ∩ U, y < h z := by
    intro x hx
    obtain ⟨y, hmy, hyx⟩ := exists_between (hm_lt x hx)
    have hev := hlsc x hx y hyx
    rw [nhdsWithin, Filter.Eventually, mem_inf_principal] at hev
    obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhds_iff.1 hev
    refine ⟨y, U, hmy, hU_sub.1, hU_sub.2, fun z ⟨hzK, hzU⟩ ↦ hU_nhds hzU hzK⟩
  choose yx Ux hmyx hUxo hxUx hUxy using hex_open
  obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun x : K ↦ Ux x.1 x.2)
    (fun x ↦ hUxo x.1 x.2) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxUx x hx⟩)
  have ht_ne : t.Nonempty := by
    by_contra hte
    rw [Finset.not_nonempty_iff_eq_empty] at hte
    obtain ⟨x₀, hx₀⟩ := hne
    have h1 := ht_sub hx₀
    simp [hte] at h1
  let y_min : EReal := t.inf' ht_ne (fun x ↦ yx x.1 x.2)
  have hm_lt_ymin : m < y_min := (Finset.lt_inf'_iff ht_ne).2 fun x _ ↦ hmyx x.1 x.2
  have hymin_le : ∀ z ∈ K, y_min ≤ h z := by
    intro z hz
    have hz_cov := ht_sub hz
    simp only [mem_iUnion, exists_prop] at hz_cov
    obtain ⟨x, hx_t, hz_Ux⟩ := hz_cov
    exact (Finset.inf'_le _ hx_t).trans (hUxy x.1 x.2 z ⟨hz, hz_Ux⟩).le
  have hymin_le_m : y_min ≤ m := le_sInf (by rintro _ ⟨z, hz, rfl⟩; exact hymin_le z hz)
  exact not_lt_of_ge hymin_le_m hm_lt_ymin

/-! ### Proposition 3.4: Generalized Łojasiewicz inequality on compact sets -/

/-- **Proposition 3.4 (`\label{SA.lem3}`, `main2024.tex:714-813`).** Let
`K ⊆ EuclideanSpace ℝ (Fin n)` be a compact, definable set in `D`, let
`g : EuclideanSpace ℝ (Fin n) → ℝ` be continuous, nonnegative, and definable on `K`, and let
`h : EuclideanSpace ℝ (Fin n) → EReal` be lower semicontinuous, nonnegative, and definable in `D`
(`IsDefinableERealFun D h`). If `{x ∈ K | h x = 0} ⊆ {x ∈ K | g x = 0}`, then
there exists a function `φ : ℝ → ℝ` that is continuous on `[0, ∞)`, `C^1` on `(0, ∞)`, strictly
increasing on `[0, ∞)`, concave on `[0, ∞)`, definable in `D` on `[0, ∞)`, and satisfies
`φ 0 = 0` and `g x ≤ φ (h x).toReal` for all `x ∈ K` with `h x ≠ ⊤`. -/
theorem exists_desingularizing_le_of_compact_definable {D : Real.OMinimalStructure} {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K)
    (hK_def : D.IsDefinable {x : Fin n → ℝ | WithLp.toLp 2 x ∈ K})
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : ContinuousOn g K)
    (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    (hg_def : D.IsDefinableFun {x : Fin n → ℝ | WithLp.toLp 2 x ∈ K}
      (fun x : Fin n → ℝ ↦ g (WithLp.toLp 2 x)))
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh_lsc : LowerSemicontinuousOn h K)
    (hh_nn : ∀ x ∈ K, 0 ≤ h x) (hh_def : IsDefinableERealFun D h)
    (hzero : ∀ x ∈ K, h x = 0 → g x = 0) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Ici 0) ∧
      ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧
      φ 0 = 0 ∧
      StrictMonoOn φ (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ici 0) φ ∧
      D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ φ (t 0)) ∧
      ∀ x ∈ K, h x ≠ ⊤ → g x ≤ φ (h x).toReal := by
  have hlinear_witness : ∀ c : ℝ, 0 < c →
      ∃ φ : ℝ → ℝ,
        ContinuousOn φ (Set.Ici 0) ∧
        ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧
        φ 0 = 0 ∧
        StrictMonoOn φ (Set.Ici 0) ∧
        ConcaveOn ℝ (Set.Ici 0) φ ∧
        D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ φ (t 0)) ∧
        (∀ t : ℝ, φ t = c * t) := by
    intro c hc
    have hIci_def := Real.OMinimalStructure.IsDefinable.const_le_coord D 0 (0 : Fin 1)
    refine ⟨fun t ↦ c * t, (continuous_const.mul continuous_id).continuousOn,
      (contDiff_const.mul contDiff_id).contDiffOn, by simp,
      fun x _ y _ hxy ↦ mul_lt_mul_of_pos_left hxy hc,
      ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩,
      (Real.OMinimalStructure.IsDefinableFun.const hIci_def c).mul
        (Real.OMinimalStructure.IsDefinableFun.proj hIci_def 0),
      fun _ ↦ rfl⟩
  by_cases hK_emp : K = ∅
  · subst hK_emp
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, _⟩ := hlinear_witness 1 zero_lt_one
    exact ⟨φ, h1, h2, h3, h4, h5, h6, fun _ hx _ ↦ False.elim hx⟩
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hK_emp
  have hbdd_g : BddAbove (g '' K) := (hK_comp.image_of_continuousOn hg_cont).bddAbove
  let M : ℝ := sSup (g '' K)
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (hg_nn x₀ hx₀).trans (le_csSup hbdd_g ⟨x₀, hx₀, rfl⟩)
  have hg_le_M : ∀ x ∈ K, g x ≤ M := fun x hx ↦ le_csSup hbdd_g ⟨x, hx, rfl⟩
  by_cases hAllZero : ∀ x ∈ K, h x ≠ ⊤ → h x = 0
  · obtain ⟨φ, h1, h2, h3, h4, h5, h6, _⟩ := hlinear_witness 1 zero_lt_one
    refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
    have hx0 := hAllZero x hx htop
    rw [hzero x hx hx0, hx0, EReal.toReal_zero, h3]
  push Not at hAllZero
  obtain ⟨xPos, hxPos_K, hxPos_top, _⟩ := hAllZero
  by_cases hNoZero : ∀ x ∈ K, h x ≠ 0
  · obtain ⟨xMin, hxMin_K, hxMin_min⟩ := exists_isMinOn_of_isCompact_lowerSemicontinuousOn
      hK_comp hK_ne hh_lsc ⟨xPos, hxPos_K, lt_top_iff_ne_top.2 hxPos_top⟩
    have hxMin_pos : (0 : EReal) < h xMin :=
      lt_of_le_of_ne (hh_nn xMin hxMin_K) (Ne.symm (hNoZero xMin hxMin_K))
    have hxMin_top : h xMin ≠ ⊤ := by
      intro htop
      have hle := hxMin_min hxPos_K
      rw [htop] at hle
      exact hxPos_top (top_le_iff.1 hle)
    let ε : ℝ := (h xMin).toReal
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      rw [← EReal.coe_lt_coe_iff, EReal.coe_zero, EReal.coe_toReal hxMin_top (hh_def.1 xMin)]
      exact hxMin_pos
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, hlin⟩ := hlinear_witness ((M + 1) / ε) (by positivity)
    refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
    have hε_le : ε ≤ (h x).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hxMin_top (hh_def.1 xMin),
        EReal.coe_toReal htop (hh_def.1 x)]
      exact hxMin_min hx
    rw [hlin]
    have hM1 : g x ≤ M + 1 := by linarith [hg_le_M x hx]
    have hdiv : (M + 1) / ε * ε = M + 1 := div_mul_cancel₀ _ hε_pos.ne'
    nlinarith [show 0 < (M + 1) / ε by positivity]
  push Not at hNoZero
  obtain ⟨xZero, hxZero_K, hxZero_eq0⟩ := hNoZero
  let Kfin : Set (Fin n → ℝ) := {x : Fin n → ℝ | WithLp.toLp 2 x ∈ K ∧ h (WithLp.toLp 2 x) ≠ ⊤}
  have hKfin_def : D.IsDefinable Kfin := (hK_def.inter hh_def.2.definable_domain).of_eq rfl
  let H_fin : Set (Fin 1 → ℝ) := (fun x : Fin n → ℝ ↦ ![(h (WithLp.toLp 2 x)).toReal]) '' Kfin
  have hH_fin_def : D.IsDefinable H_fin := by
    have hmap : D.IsDefinableMap Kfin (fun x : Fin n → ℝ ↦ ![(h (WithLp.toLp 2 x)).toReal]) :=
      ⟨hKfin_def, fun i ↦ by fin_cases i; exact hh_def.2.mono hKfin_def fun _ hx ↦ hx.2⟩
    exact Real.OMinimalStructure.IsDefinable.image_map hmap hKfin_def Subset.rfl
  let I : Set ℝ := {t : ℝ | ![t] ∈ H_fin}
  have hI_fupi : I.IsFiniteUnionOfPointsAndIntervals :=
    hH_fin_def.isFiniteUnionOfPointsAndIntervals_fin_one
  have hI_nn : I ⊆ Set.Ici 0 := by
    rintro t ⟨x, ⟨hxK, htop⟩, hxt⟩
    have ht_eq : (h (WithLp.toLp 2 x)).toReal = t := congrFun hxt 0
    rw [mem_Ici, ← ht_eq, ← EReal.coe_le_coe_iff, EReal.coe_zero,
      EReal.coe_toReal htop (hh_def.1 _)]
    exact hh_nn _ hxK
  have h0_mem_I : (0 : ℝ) ∈ I := by
    refine ⟨xZero.ofLp, ⟨by simpa using hxZero_K, by simp [hxZero_eq0]⟩, ?_⟩
    ext i; fin_cases i; simp [hxZero_eq0]
  by_cases hIso : ∃ ε > (0 : ℝ), ∀ t ∈ I, t ≠ 0 → ε ≤ t
  · obtain ⟨ε, hε_pos, hε_bound⟩ := hIso
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, hlin⟩ := hlinear_witness ((M + 1) / ε) (by positivity)
    refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
    by_cases hx0 : h x = 0
    · rw [hzero x hx hx0, hx0, EReal.toReal_zero, h3]
    · have ht_mem : (h x).toReal ∈ I := by
        refine ⟨x.ofLp, ⟨by simpa using hx, by simpa using htop⟩, ?_⟩
        ext i; fin_cases i; simp
      have ht_ne0 : (h x).toReal ≠ 0 := by
        intro htr0
        apply hx0
        rw [← EReal.coe_toReal htop (hh_def.1 x), htr0, EReal.coe_zero]
      have hε_le := hε_bound (h x).toReal ht_mem ht_ne0
      rw [hlin]
      have hM1 : g x ≤ M + 1 := by linarith [hg_le_M x hx]
      have hdiv : (M + 1) / ε * ε = M + 1 := div_mul_cancel₀ _ hε_pos.ne'
      nlinarith [show 0 < (M + 1) / ε by positivity]
  obtain ⟨T, hT_pos, hT_sub⟩ := exists_Icc_zero_subset_of_not_isolated hI_fupi hI_nn h0_mem_I hIso
  let fiberVal : ℝ → Set ℝ := fun t ↦
    {y : ℝ | ∃ x : Fin n → ℝ,
      WithLp.toLp 2 x ∈ K ∧ h (WithLp.toLp 2 x) = (t : EReal) ∧ y = g (WithLp.toLp 2 x)}
  have hfiber_ne : ∀ t ∈ Set.Icc 0 T, (fiberVal t).Nonempty := fun t ht ↦ by
    obtain ⟨x, ⟨hxK, htop⟩, hxt⟩ := hT_sub ht
    have ht_eq : (h (WithLp.toLp 2 x)).toReal = t := congrFun hxt 0
    refine ⟨g (WithLp.toLp 2 x), x, hxK, ?_, rfl⟩
    rw [← ht_eq, EReal.coe_toReal htop (hh_def.1 _)]
  have hfiber_bdd : ∀ t : ℝ, BddAbove (fiberVal t) := fun t ↦
    ⟨M, by rintro y ⟨x, hxK, _, rfl⟩; exact hg_le_M _ hxK⟩
  let μ : ℝ → ℝ := fun t ↦ sSup (fiberVal t)
  have hμ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ μ t := fun t ht ↦ by
    obtain ⟨_, x, hxK, hxt, rfl⟩ := hfiber_ne t ht
    exact (hg_nn _ hxK).trans (le_csSup (hfiber_bdd t) ⟨x, hxK, hxt, rfl⟩)
  have hμ0 : μ 0 = 0 := by
    refine le_antisymm (csSup_le (hfiber_ne 0 (left_mem_Icc.2 hT_pos.le)) ?_)
      (hμ_nn 0 (left_mem_Icc.2 hT_pos.le))
    rintro y ⟨x, hxK, hx0, rfl⟩
    rw [EReal.coe_zero] at hx0
    exact (hzero _ hxK hx0).le
  have hg_le_μ : ∀ x ∈ K, ∀ t ∈ Set.Icc 0 T, h x = (t : EReal) → g x ≤ μ t :=
    fun x hx t _ hxt ↦
      le_csSup (hfiber_bdd t) ⟨x.ofLp, by simpa using hx, by simpa using hxt, by simp⟩
  have hμ_def : D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Icc 0 T} (fun t ↦ μ (t 0)) := by
    let S_rel : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ |
      ∃ x : Fin n → ℝ,
        WithLp.toLp 2 x ∈ K ∧
        h (WithLp.toLp 2 x) = (z 0 : EReal) ∧
        z 1 = g (WithLp.toLp 2 x)}
    have hS_rel_def : D.IsDefinable S_rel := by
      have h1 : D.IsDefinable {w : Fin (2 + n) → ℝ |
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) ∈ K} :=
        hK_def.preimage_splitRight
      have h2 : D.IsDefinable {w : Fin (2 + n) → ℝ |
          h (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w)) ≠ ⊤} :=
        hh_def.2.definable_domain.preimage_splitRight
      have h3 : D.IsDefinable {w : Fin (2 + n) → ℝ |
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) ∈ {u | h u ≠ ⊤} ∧
            w 0 = (h (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w))).toReal} := by
        let σ : Fin (n + 1) → Fin (2 + n) :=
          Fin.lastCases (0 : Fin (2 + n)) (fun i ↦ Fin.natAdd 2 i)
        refine (hh_def.2.preimage_coord σ).of_eq ?_
        have hinit : ∀ w : Fin (2 + n) → ℝ,
            Fin.init (w ∘ σ) = Real.OMinimalStructure.splitRight w := fun w ↦ by
          ext i
          simp only [Fin.init, Function.comp_apply, σ, Fin.lastCases_castSucc]
          conv_lhs => rw [← Real.OMinimalStructure.append_splitLeft_splitRight w]
          exact Fin.append_right _ _ i
        ext w
        dsimp only [mem_ofPred_eq, Function.comp_apply]
        rw [hinit w]
        dsimp only [σ]
        rw [Fin.lastCases_last]
      have h4 : D.IsDefinable {w : Fin (2 + n) → ℝ |
          WithLp.toLp 2 (Real.OMinimalStructure.splitRight w) ∈ K ∧
            w 1 = g (WithLp.toLp 2 (Real.OMinimalStructure.splitRight w))} := by
        let σ : Fin (n + 1) → Fin (2 + n) :=
          Fin.lastCases (1 : Fin (2 + n)) (fun i ↦ Fin.natAdd 2 i)
        refine (hg_def.preimage_coord σ).of_eq ?_
        have hinit : ∀ w : Fin (2 + n) → ℝ,
            Fin.init (w ∘ σ) = Real.OMinimalStructure.splitRight w := fun w ↦ by
          ext i
          simp only [Fin.init, Function.comp_apply, σ, Fin.lastCases_castSucc]
          conv_lhs => rw [← Real.OMinimalStructure.append_splitLeft_splitRight w]
          exact Fin.append_right _ _ i
        ext w
        dsimp only [mem_ofPred_eq, Function.comp_apply]
        rw [hinit w]
        dsimp only [σ]
        rw [Fin.lastCases_last]
      refine ((h1.inter h2).inter (h3.inter h4)).exists_append.of_eq (Set.ext fun z ↦ ?_)
      simp only [S_rel, mem_ofPred_eq, mem_inter_iff, Real.OMinimalStructure.splitRight_append]
      have h1eq : (1 : Fin (2 + n)) = Fin.castAdd n (1 : Fin 2) := by
        ext
        simp only [Fin.val_one', Fin.val_castAdd]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun ⟨x, ⟨hxK, htop⟩, ⟨_, h0⟩, ⟨_, h1⟩⟩ ↦ ?_,
        fun ⟨x, hxK, h0, h1⟩ ↦ ⟨x, ⟨hxK, ?_⟩, ⟨?_, ?_⟩, ⟨hxK, ?_⟩⟩⟩
      · have hz0 : Fin.append z x 0 = z 0 := Fin.append_left z x (0 : Fin 2)
        have hz1 : Fin.append z x 1 = z 1 := by
          rw [h1eq]
          exact Fin.append_left z x (1 : Fin 2)
        rw [hz0] at h0
        rw [hz1] at h1
        refine ⟨x, hxK, ?_, h1⟩
        rw [h0, EReal.coe_toReal htop (hh_def.1 _)]
      · rw [h0]; exact EReal.coe_ne_top _
      · rw [h0]; exact EReal.coe_ne_top _
      · have hz0 : Fin.append z x 0 = z 0 := Fin.append_left z x (0 : Fin 2)
        rw [hz0, h0, EReal.toReal_coe]
      · have hz1 : Fin.append z x 1 = z 1 := by
          rw [h1eq]
          exact Fin.append_left z x (1 : Fin 2)
        rw [hz1, h1]
    have hinf_def :=
      Real.OMinimalStructure.IsDefinableFun.infDist_fiber (p := 1) (n := 1) hS_rel_def
    let U_dom : Set (Fin 1 → ℝ) := {t : Fin 1 → ℝ | t 0 ∈ Set.Icc 0 T}
    have hU_dom : D.IsDefinable U_dom :=
      (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 0).inter
        (Real.OMinimalStructure.IsDefinable.coord_le_const D 0 T)
    let wPair : (Fin 1 → ℝ) → Fin (1 + 1) → ℝ := fun t i ↦ if i = 0 then t 0 else M
    have hmap : D.IsDefinableMap U_dom wPair :=
      ⟨hU_dom, fun i ↦ by
        fin_cases i
        · exact Real.OMinimalStructure.IsDefinableFun.proj hU_dom 0
        · exact Real.OMinimalStructure.IsDefinableFun.const hU_dom M⟩
    have hcomp := hinf_def.comp_map hmap (fun t ht ↦ by
      obtain ⟨y, hy⟩ := hfiber_ne (t 0) ht
      have hL : Real.OMinimalStructure.splitLeft (wPair t) = ![t 0] :=
        funext fun i ↦ by fin_cases i; rfl
      refine ⟨![y], ?_⟩
      dsimp only [S_rel, mem_ofPred_eq]
      rw [hL]
      exact hy)
    refine ((Real.OMinimalStructure.IsDefinableFun.const hU_dom M).sub hcomp).congr fun t ht ↦ ?_
    have hset_eq : {y : Fin 1 → ℝ |
        Fin.append (Real.OMinimalStructure.splitLeft (wPair t)) y ∈ S_rel} =
        {y : Fin 1 → ℝ | y 0 ∈ fiberVal (t 0)} := by
      have hL : Real.OMinimalStructure.splitLeft (wPair t) = ![t 0] :=
        funext fun i ↦ by fin_cases i; rfl
      ext y
      dsimp only [S_rel, fiberVal, mem_ofPred_eq]
      rw [hL]
      rfl
    have hinf_eq : Metric.infDist
        (Real.OMinimalStructure.splitRight (wPair t))
        {y : Fin 1 → ℝ | y 0 ∈ fiberVal (t 0)} = Metric.infDist M (fiberVal (t 0)) := by
      have hR : Real.OMinimalStructure.splitRight (wPair t) = ![M] := by
        ext i; fin_cases i; rfl
      rw [hR]
      refine le_antisymm ?_ ?_
      · rw [Metric.le_infDist (hfiber_ne (t 0) ht)]
        intro y hy
        have hd := Metric.infDist_le_dist_of_mem
          (s := {w : Fin 1 → ℝ | w 0 ∈ fiberVal (t 0)}) (x := (![M] : Fin 1 → ℝ))
          (y := ![y]) (by simpa using hy)
        have hdist_le : dist (![M] : Fin 1 → ℝ) (![y] : Fin 1 → ℝ) ≤ |M - y| := by
          rw [dist_pi_le_iff (abs_nonneg _)]
          intro i; fin_cases i; exact le_rfl
        exact hd.trans hdist_le
      · have hne1 : ({w : Fin 1 → ℝ | w 0 ∈ fiberVal (t 0)}).Nonempty := by
          obtain ⟨y, hy⟩ := hfiber_ne (t 0) ht
          exact ⟨![y], by simpa using hy⟩
        rw [Metric.le_infDist hne1]
        intro w hw
        have hd := Metric.infDist_le_dist_of_mem (x := M) (s := fiberVal (t 0)) (y := w 0) hw
        have hdist_ge : |M - w 0| ≤ dist (![M] : Fin 1 → ℝ) w :=
          dist_le_pi_dist (![M] : Fin 1 → ℝ) w 0
        exact hd.trans hdist_ge
    dsimp only [Function.comp_apply]
    rw [hset_eq, hinf_eq]
    have hM_sub : Metric.infDist M (fiberVal (t 0)) = M - μ (t 0) := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup (hfiber_ne (t 0) ht)
          (sub_lt_self (μ (t 0)) hδ)
        have hd := Metric.infDist_le_dist_of_mem (x := M) hy
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by
          rcases hy with ⟨x, hxK, _, rfl⟩; exact hg_le_M _ hxK))] at hd
        linarith
      · rw [Metric.le_infDist (hfiber_ne (t 0) ht)]
        intro y hy
        have hy_le : y ≤ M := by rcases hy with ⟨x, hxK, _, rfl⟩; exact hg_le_M _ hxK
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy_le)]
        linarith [le_csSup (hfiber_bdd (t 0)) hy]
    dsimp only [μ] at hM_sub ⊢
    linarith
  have hμ_cont0 : ContinuousWithinAt μ (Set.Icc 0 T) 0 := by
    rw [Metric.continuousWithinAt_iff, hμ0]
    intro δ hδ
    by_contra! hnot
    have hex_seq : ∀ k : ℕ, ∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        0 < t ∧ t ≤ 1 / ((k : ℝ) + 1) ∧ x ∈ K ∧ h x = (t : EReal) ∧ δ / 2 ≤ g x := by
      intro k
      let ηk : ℝ := min T (1 / ((k : ℝ) + 1))
      have hηk_pos : 0 < ηk := lt_min hT_pos (by positivity)
      obtain ⟨t, ht_icc, ht_lt, ht_ge⟩ := hnot ηk hηk_pos
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hμ_nn t ht_icc)] at ht_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_icc.1] at ht_lt
      have ht_pos : 0 < t := by
        by_contra! ht0
        have : t = 0 := le_antisymm ht0 ht_icc.1
        subst this; rw [hμ0] at ht_ge; linarith
      obtain ⟨y, ⟨xu, hxK, hxt, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup (hfiber_ne t ht_icc)
        (show μ t - δ / 2 < μ t by linarith)
      exact ⟨t, WithLp.toLp 2 xu, ht_pos, ht_lt.le.trans (min_le_right _ _),
        hxK, hxt, by linarith⟩
    choose tk xk htk_pos htk_le hxk_K hxk_h hxk_g using hex_seq
    obtain ⟨xLim, hxLim_K, φ_sub, hφ_mono, hxk_lim⟩ := hK_comp.tendsto_subseq hxk_K
    have hsub_nhds : Tendsto (fun k ↦ xk (φ_sub k)) atTop (𝓝[K] xLim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxk_lim
        (Eventually.of_forall fun k ↦ hxk_K (φ_sub k))
    have hg_lim : Tendsto (fun k ↦ g (xk (φ_sub k))) atTop (𝓝 (g xLim)) :=
      (hg_cont xLim hxLim_K).tendsto.comp hsub_nhds
    have hg_xLim_ge : δ / 2 ≤ g xLim :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hg_lim
        (Eventually.of_forall fun k ↦ hxk_g (φ_sub k))
    have htk_lim : Tendsto (fun k ↦ tk (φ_sub k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (htk_pos (φ_sub k)).le) (fun k ↦ htk_le (φ_sub k)) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hh_lim : Tendsto (fun k ↦ h (xk (φ_sub k))) atTop (𝓝 (0 : EReal)) := by
      have heq : (fun k ↦ h (xk (φ_sub k))) = fun k ↦ ((tk (φ_sub k) : ℝ) : EReal) := by
        ext k; exact hxk_h (φ_sub k)
      rw [heq, ← EReal.coe_zero]
      exact (continuous_coe_real_ereal.tendsto 0).comp htk_lim
    have hh_xLim_le : h xLim ≤ 0 := by
      by_contra! hpos
      obtain ⟨y, h0y, hyx⟩ := exists_between hpos
      have hev1 : ∀ᶠ k in atTop, y < h (xk (φ_sub k)) :=
        hsub_nhds.eventually (hh_lsc xLim hxLim_K y hyx)
      have hev2 : ∀ᶠ k in atTop, h (xk (φ_sub k)) < y :=
        hh_lim.eventually (Iio_mem_nhds h0y)
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      exact lt_asymm hk1 hk2
    have hh_xLim0 : h xLim = 0 := le_antisymm hh_xLim_le (hh_nn xLim hxLim_K)
    rw [hzero xLim hxLim_K hh_xLim0] at hg_xLim_ge
    linarith
  have hμ_def_ioo : D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 T} (fun t ↦ μ (t 0)) :=
    hμ_def.mono ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 0).inter
      (Real.OMinimalStructure.IsDefinable.coord_lt_const D 0 T)) (fun _ ht ↦ Ioo_subset_Icc_self ht)
  obtain ⟨k₁, t₁, ht₁_mono, ht₁_0, ht₁_last, hcells₁⟩ :=
    exists_strictMono_partition_Ioo_contDiffOn hT_pos hμ_def_ioo 2
  let ε₀ : ℝ := t₁ (Fin.succ 0)
  have hε₀_pos : 0 < ε₀ := by
    have hlt := ht₁_mono (Fin.castSucc_lt_succ (i := 0))
    rwa [Fin.castSucc_zero, ht₁_0] at hlt
  have hε₀_le_T : ε₀ ≤ T := by
    have hle := ht₁_mono.monotone (Fin.le_last (Fin.succ 0))
    rwa [ht₁_last] at hle
  obtain ⟨hμ_cd2, hμ_reg⟩ := hcells₁ 0
  rw [Fin.castSucc_zero, ht₁_0] at hμ_cd2 hμ_reg
  let ε₁ : ℝ := ε₀ / 2
  have hε₁_pos : 0 < ε₁ := half_pos hε₀_pos
  have hε₁_lt_ε₀ : ε₁ < ε₀ := half_lt_self hε₀_pos
  have hε₁_le_T : ε₁ ≤ T := hε₁_lt_ε₀.le.trans hε₀_le_T
  have hμ_cont_Icc1 : ContinuousOn μ (Set.Icc 0 ε₁) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hμ_cont0.mono (Icc_subset_Icc_right hε₁_le_T)
    · exact ((hμ_cd2.continuousOn s ⟨hs_pos, hs.2.trans_lt hε₁_lt_ε₀⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hs_pos, hs.2.trans_lt hε₁_lt_ε₀⟩)).continuousWithinAt
  rcases hμ_reg with ⟨C_const, hC_const⟩ | hμ_smono_ioo | hμ_santi_ioo
  · have hC0 : C_const = 0 := by
      have hlim_c : Tendsto μ (𝓝[>] 0) (𝓝 C_const) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos)
          fun s hs ↦ (hC_const s hs).symm)
      have hlim_0 : Tendsto μ (𝓝[>] 0) (𝓝 0) := by
        have hcont_sub : ContinuousWithinAt μ (Set.Icc 0 ε₀) 0 :=
          hμ_cont0.mono (Icc_subset_Icc_right hε₀_le_T)
        rw [ContinuousWithinAt, hμ0] at hcont_sub
        refine hcont_sub.mono_left (nhdsWithin_le_iff.2 ?_)
        exact Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε₀_pos)))
          fun s ⟨hs0, hslt⟩ ↦ ⟨hs0.le, hslt.le⟩
      exact tendsto_nhds_unique hlim_c hlim_0
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, hlin⟩ := hlinear_witness ((M + 1) / ε₁) (by positivity)
    refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
    rw [hlin]
    by_cases ht_le : (h x).toReal ≤ ε₁
    · have ht_icc : (h x).toReal ∈ Set.Icc 0 ε₁ := by
        refine ⟨?_, ht_le⟩
        rw [← EReal.coe_le_coe_iff, EReal.coe_zero, EReal.coe_toReal htop (hh_def.1 x)]
        exact hh_nn x hx
      have hg_le : g x ≤ μ (h x).toReal :=
        hg_le_μ x hx (h x).toReal (Icc_subset_Icc_right hε₁_le_T ht_icc)
          (EReal.coe_toReal htop (hh_def.1 x)).symm
      have hμ_eq0 : μ (h x).toReal = 0 := by
        rcases eq_or_lt_of_le ht_icc.1 with h0 | hpos
        · rw [← h0, hμ0]
        · rw [hC_const _ ⟨hpos, ht_icc.2.trans_lt hε₁_lt_ε₀⟩, hC0]
      have hrhs_nn : 0 ≤ (M + 1) / ε₁ * (h x).toReal := mul_nonneg (by positivity) ht_icc.1
      linarith
    · push Not at ht_le
      have hM1 : g x ≤ M + 1 := by linarith [hg_le_M x hx]
      have hdiv : (M + 1) / ε₁ * ε₁ = M + 1 := div_mul_cancel₀ _ hε₁_pos.ne'
      nlinarith [show 0 < (M + 1) / ε₁ by positivity]
  · have hμ_cd1_ioo1 : ContDiffOn ℝ 1 μ (Set.Ioo 0 ε₁) :=
      (hμ_cd2.mono (Ioo_subset_Ioo_right hε₁_lt_ε₀.le)).of_le (by norm_num)
    have hμ_smono_icc1 : StrictMonoOn μ (Set.Icc 0 ε₁) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · rw [hμ0]
        have hy2_ioo : y / 2 ∈ Set.Ioo 0 ε₀ :=
          ⟨half_pos hxy, (half_lt_self hxy).trans_le (hy.2.trans_lt hε₁_lt_ε₀).le⟩
        have hy_ioo : y ∈ Set.Ioo 0 ε₀ := ⟨hxy, hy.2.trans_lt hε₁_lt_ε₀⟩
        exact (hμ_nn (y / 2)
          ⟨(half_pos hxy).le, (half_lt_self hxy).le.trans (hy.2.trans hε₁_le_T)⟩).trans_lt
          (hμ_smono_ioo hy2_ioo hy_ioo (half_lt_self hxy))
      · exact hμ_smono_ioo ⟨hx_pos, hx.2.trans_lt hε₁_lt_ε₀⟩
          ⟨hx_pos.trans hxy, hy.2.trans_lt hε₁_lt_ε₀⟩ hxy
    have hμ'_def : D.IsDefinableFun {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 ε₁}
        (fun t ↦ deriv μ (t 0)) := by
      have hpd := Real.OMinimalStructure.IsDefinableFun.partialDeriv
        (isOpen_Ioo.preimage (continuous_apply 0))
        (hμ_def.mono ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 0).inter
          (Real.OMinimalStructure.IsDefinable.coord_lt_const D 0 ε₁))
          (fun _ ht ↦ Icc_subset_Icc_right hε₁_le_T (Ioo_subset_Icc_self ht))) 0
      have hupd : ∀ x : Fin 1 → ℝ, (fun s : ℝ ↦ μ (Function.update x 0 s 0)) = μ := fun _ ↦ by
        ext s; simp
      have hdom : {x : Fin 1 → ℝ | x ∈ {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 ε₁} ∧
          DifferentiableAt ℝ (fun s : ℝ ↦ μ (Function.update x 0 s 0)) (x 0)} =
          {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 ε₁} := by
        ext x
        simp only [mem_ofPred_eq, hupd, and_iff_left_iff_imp]
        intro hx
        exact ((hμ_cd1_ioo1.differentiableOn one_ne_zero) (x 0) hx).differentiableAt
          (isOpen_Ioo.mem_nhds hx)
      change D.IsDefinableFun
        {x : Fin 1 → ℝ | x ∈ {t : Fin 1 → ℝ | t 0 ∈ Set.Ioo 0 ε₁} ∧
          DifferentiableAt ℝ (fun s : ℝ ↦ μ (Function.update x 0 s 0)) (x 0)}
        (Real.OMinimalStructure.partialDeriv 0 (fun t : Fin 1 → ℝ ↦ μ (t 0))) at hpd
      rw [hdom] at hpd
      exact hpd.congr fun x _ ↦ by
        change deriv (fun s : ℝ ↦ μ (Function.update x 0 s 0)) (x 0) = deriv μ (x 0)
        congr 1
    obtain ⟨k₂, t₂, ht₂_mono, ht₂_0, ht₂_last, hcells₂⟩ :=
      exists_strictMono_partition_Ioo_contDiffOn hε₁_pos hμ'_def 1
    have ht₂1_pos : 0 < t₂ (Fin.succ 0) := by
      have hlt := ht₂_mono (Fin.castSucc_lt_succ (i := 0))
      rwa [Fin.castSucc_zero, ht₂_0] at hlt
    have ht₂1_le_ε₁ : t₂ (Fin.succ 0) ≤ ε₁ := by
      have hle := ht₂_mono.monotone (Fin.le_last (Fin.succ 0))
      rwa [ht₂_last] at hle
    let ε₂ : ℝ := t₂ (Fin.succ 0) / 2
    have hε₂_pos : 0 < ε₂ := half_pos ht₂1_pos
    have hε₂_lt_t₂1 : ε₂ < t₂ (Fin.succ 0) := half_lt_self ht₂1_pos
    have hε₂_lt_ε₁ : ε₂ < ε₁ := hε₂_lt_t₂1.trans_le ht₂1_le_ε₁
    have hε₂_lt_ε₀ : ε₂ < ε₀ := hε₂_lt_ε₁.trans hε₁_lt_ε₀
    have hε₂_le_T : ε₂ ≤ T := hε₂_lt_ε₁.le.trans hε₁_le_T
    obtain ⟨hμ'_cd1, hμ'_reg⟩ := hcells₂ 0
    rw [Fin.castSucc_zero, ht₂_0] at hμ'_cd1 hμ'_reg
    have hμ_cd2_at_ε₂ : ContDiffAt ℝ 2 μ ε₂ :=
      hμ_cd2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hε₂_pos, hε₂_lt_ε₀⟩)
    have hμ_deriv_at_ε₂ : HasDerivAt μ (deriv μ ε₂) ε₂ :=
      (hμ_cd2_at_ε₂.differentiableAt (by norm_num)).hasDerivAt
    have hμ'_cont_at_ε₂ : ContinuousAt (deriv μ) ε₂ := by
      have hcd1 : ContDiffOn ℝ 1 (deriv μ) (Set.Ioo 0 ε₀) := by
        have hcd2' : ContDiffOn ℝ ((1 : ℕ) + 1) μ (Set.Ioo 0 (t₁ (Fin.succ 0))) := hμ_cd2
        rw [contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn] at hcd2'
        exact hcd2'.2.2.congr fun s hs ↦ (derivWithin_of_isOpen isOpen_Ioo hs).symm
      exact (hcd1.continuousOn ε₂ ⟨hε₂_pos, hε₂_lt_ε₀⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hε₂_pos, hε₂_lt_ε₀⟩)
    have hμ_smono_icc2 : StrictMonoOn μ (Set.Icc 0 ε₂) :=
      hμ_smono_icc1.mono (Icc_subset_Icc_right hε₂_lt_ε₁.le)
    have hμ_ε₂_pos : 0 < μ ε₂ := by
      rw [← hμ0]
      exact hμ_smono_icc2 (left_mem_Icc.2 hε₂_pos.le) (right_mem_Icc.2 hε₂_pos.le) hε₂_pos
    have hμ_deriv_ioo2 : ∀ t ∈ Set.Ioo 0 ε₂, HasDerivAt μ (deriv μ t) t := fun t ht ↦
      ((hμ_cd2.differentiableOn (by norm_num)) t ⟨ht.1, ht.2.trans hε₂_lt_ε₀⟩).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hε₂_lt_ε₀⟩) |>.hasDerivAt
    have hconcave_branch : AntitoneOn (deriv μ) (Set.Ioo 0 (t₂ (Fin.succ 0))) →
        ∃ φ : ℝ → ℝ,
          ContinuousOn φ (Set.Ici 0) ∧ ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧ φ 0 = 0 ∧
          StrictMonoOn φ (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) φ ∧
          D.IsDefinableFun {t : Fin 1 → ℝ | 0 ≤ t 0} (fun t ↦ φ (t 0)) ∧
          ∀ x ∈ K, h x ≠ ⊤ → g x ≤ φ (h x).toReal := by
      intro hμ'_anti_all
      have hμ'_ε₂_pos : 0 < deriv μ ε₂ := by
        let mid : ℝ := (ε₂ + t₂ (Fin.succ 0)) / 2
        have hε₂_lt_mid : ε₂ < mid := by dsimp only [mid]; linarith
        have hmid_lt_t₂1 : mid < t₂ (Fin.succ 0) := by dsimp only [mid]; linarith
        have hmid_lt_ε₀ : mid < ε₀ := hmid_lt_t₂1.trans_le (ht₂1_le_ε₁.trans hε₁_lt_ε₀.le)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) hε₂_lt_mid
          (hμ_cont_Icc1.mono (Icc_subset_Icc hε₂_pos.le (hmid_lt_t₂1.le.trans ht₂1_le_ε₁)))
          (fun t ht ↦ ((hμ_cd2.differentiableOn (by norm_num)) t
            ⟨hε₂_pos.trans ht.1, ht.2.trans hmid_lt_ε₀⟩).differentiableAt
            (isOpen_Ioo.mem_nhds ⟨hε₂_pos.trans ht.1, ht.2.trans hmid_lt_ε₀⟩) |>.hasDerivAt)
        have hslope_pos : 0 < deriv μ c := by
          rw [hslope]
          exact div_pos (sub_pos.2 (hμ_smono_icc1 ⟨hε₂_pos.le, hε₂_lt_ε₁.le⟩
            ⟨hε₂_pos.le.trans hε₂_lt_mid.le, hmid_lt_t₂1.le.trans ht₂1_le_ε₁⟩ hε₂_lt_mid))
            (sub_pos.2 hε₂_lt_mid)
        exact hslope_pos.trans_le (hμ'_anti_all ⟨hε₂_pos, hε₂_lt_t₂1⟩
          ⟨hε₂_pos.trans hc.1, hc.2.trans hmid_lt_t₂1⟩ hc.1.le)
      let C₀ : ℝ := max 1 ((M + 1) / μ ε₂)
      have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
      have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge1
      let φ : ℝ → ℝ := fun t ↦ if t ≤ ε₂ then C₀ * μ t else C₀ * (μ ε₂ + deriv μ ε₂ * (t - ε₂))
      let φ' : ℝ → ℝ := fun t ↦ if t ≤ ε₂ then C₀ * deriv μ t else C₀ * deriv μ ε₂
      have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
        intro t ht
        rcases lt_trichotomy t ε₂ with hlt | rfl | hgt
        · have h1 : ContinuousOn (fun s ↦ C₀ * μ s) (Set.Icc 0 ε₂) :=
            continuousOn_const.mul (hμ_cont_Icc1.mono (Icc_subset_Icc_right hε₂_lt_ε₁.le))
          have hφ_eq : Set.EqOn φ (fun s ↦ C₀ * μ s) (Set.Icc 0 ε₂) := fun s hs ↦ by
            simp [φ, hs.2]
          have hmem : Set.Icc 0 ε₂ ∈ 𝓝[Set.Ici 0] t :=
            Filter.mem_of_superset
              (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
              fun s ⟨hs0, hslt⟩ ↦ ⟨hs0, hslt.le⟩
          exact ((h1.congr hφ_eq) t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem
        · have h1 : ContinuousWithinAt φ (Set.Icc 0 ε₂) ε₂ := by
            have hc1 : ContinuousOn (fun s ↦ C₀ * μ s) (Set.Icc 0 ε₂) :=
              continuousOn_const.mul (hμ_cont_Icc1.mono (Icc_subset_Icc_right hε₂_lt_ε₁.le))
            exact (hc1.congr fun s hs ↦ by simp [φ, hs.2]) ε₂ (right_mem_Icc.2 hε₂_pos.le)
          have h2 : ContinuousWithinAt φ (Set.Ici ε₂) ε₂ := by
            have hc2 : ContinuousOn (fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂))) (Set.Ici ε₂) := by
              fun_prop
            refine (hc2.congr fun s hs ↦ ?_) ε₂ self_mem_Ici
            rcases eq_or_lt_of_le hs with rfl | hgt'
            · simp [φ]
            · simp [φ, not_le.2 hgt']
          have hu := h1.union h2
          rw [Icc_union_Ici_eq_Ici hε₂_pos.le] at hu
          exact hu
        · have h2 : ContinuousOn (fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂))) (Set.Ici ε₂) := by
            fun_prop
          have hφ_eq : Set.EqOn φ (fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂))) (Set.Ici ε₂) :=
            fun s hs ↦ by
              rcases eq_or_lt_of_le hs with rfl | hgt'
              · simp [φ]
              · simp [φ, not_le.2 hgt']
          have hmem : Set.Ici ε₂ ∈ 𝓝[Set.Ici 0] t :=
            Filter.mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hslt ↦ hslt.le
          exact ((h2.congr hφ_eq) t hgt.le).mono_of_mem_nhdsWithin hmem
      have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (φ' t) t := by
        intro t ht
        rcases lt_trichotomy t ε₂ with hlt | rfl | hgt
        · have hev : φ =ᶠ[𝓝 t] fun s ↦ C₀ * μ s :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp [φ, le_of_lt hs]
          simpa [φ', hlt.le] using
            ((hμ_deriv_ioo2 t ⟨ht, hlt⟩).const_mul C₀).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt φ (C₀ * deriv μ ε₂) (Set.Iic ε₂) ε₂ := by
            refine ((hμ_deriv_at_ε₂.const_mul C₀).hasDerivWithinAt).congr_of_eventuallyEq
              (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≤ ε₂) ↦ by simp [φ, hs])
              (by simp [φ])
          have hright : HasDerivWithinAt φ (C₀ * deriv μ ε₂) (Set.Ici ε₂) ε₂ := by
            have hd : HasDerivAt (fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂)))
                (C₀ * deriv μ ε₂) ε₂ := by
              have h1 : HasDerivAt (fun s : ℝ ↦ μ ε₂ + deriv μ ε₂ * (s - ε₂))
                  (deriv μ ε₂) ε₂ := by
                simpa using
                  ((hasDerivAt_id ε₂).sub_const ε₂ |>.const_mul (deriv μ ε₂)).const_add (μ ε₂)
              exact h1.const_mul C₀
            refine hd.hasDerivWithinAt.congr_of_eventuallyEq
              (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_) ?_
            · rcases eq_or_lt_of_le hs with rfl | hgt'
              · simp [φ]
              · simp [φ, not_le.2 hgt']
            · simp [φ]
          have hu := hleft.union hright
          rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu
          simpa [φ'] using hu
        · have hev : φ =ᶠ[𝓝 t] fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂)) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by simp [φ, not_le.2 hs]
          have hd : HasDerivAt (fun s ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (s - ε₂)))
              (C₀ * deriv μ ε₂) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ μ ε₂ + deriv μ ε₂ * (s - ε₂))
                (deriv μ ε₂) t := by
              simpa using
                ((hasDerivAt_id t).sub_const ε₂ |>.const_mul (deriv μ ε₂)).const_add (μ ε₂)
            exact h1.const_mul C₀
          simpa [φ', not_le.2 hgt] using hd.congr_of_eventuallyEq hev
      have hφ'_cont : ContinuousOn φ' (Set.Ioi 0) := by
        intro t ht
        rcases lt_trichotomy t ε₂ with hlt | rfl | hgt
        · have hc1 : ContinuousOn (fun s ↦ C₀ * deriv μ s) (Set.Ioo 0 ε₂) :=
            continuousOn_const.mul (hμ'_cd1.continuousOn.mono (Ioo_subset_Ioo_right hε₂_lt_t₂1.le))
          have hmem : Set.Ioo 0 ε₂ ∈ 𝓝[Set.Ioi 0] t :=
            nhdsWithin_le_nhds (Ioo_mem_nhds ht hlt)
          exact ((hc1.congr fun s hs ↦ by simp [φ', hs.2.le]) t ⟨ht, hlt⟩).mono_of_mem_nhdsWithin
            hmem
        · have hleft : ContinuousWithinAt φ' (Set.Ioc 0 ε₂) ε₂ := by
            have hc1 : ContinuousOn (fun s ↦ C₀ * deriv μ s) (Set.Ioc 0 ε₂) := by
              intro s hs
              rcases eq_or_lt_of_le hs.2 with rfl | hlt'
              · exact (continuousAt_const.mul hμ'_cont_at_ε₂).continuousWithinAt
              · exact (((hμ'_cd1.continuousOn s ⟨hs.1, hlt'.trans hε₂_lt_t₂1⟩).continuousAt
                  (isOpen_Ioo.mem_nhds ⟨hs.1, hlt'.trans hε₂_lt_t₂1⟩)).const_mul
                  C₀).continuousWithinAt
            exact (hc1.congr fun s hs ↦ by simp [φ', hs.2]) ε₂ ⟨hε₂_pos, le_rfl⟩
          have hright : ContinuousWithinAt φ' (Set.Ici ε₂) ε₂ := by
            have hc2 : ContinuousOn (fun _ : ℝ ↦ C₀ * deriv μ ε₂) (Set.Ici ε₂) := continuousOn_const
            refine (hc2.congr fun s hs ↦ ?_) ε₂ self_mem_Ici
            rcases eq_or_lt_of_le hs with rfl | hgt'
            · simp [φ']
            · simp [φ', not_le.2 hgt']
          have hu := hleft.union hright
          rw [Ioc_union_Ici_eq_Ioi hε₂_pos] at hu
          exact hu
        · have hc2 : ContinuousOn (fun _ : ℝ ↦ C₀ * deriv μ ε₂) (Set.Ici ε₂) := continuousOn_const
          have hmem : Set.Ici ε₂ ∈ 𝓝[Set.Ioi 0] t :=
            Filter.mem_of_superset (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hslt ↦ hslt.le
          refine ((hc2.congr fun s hs ↦ ?_) t hgt.le).mono_of_mem_nhdsWithin hmem
          rcases eq_or_lt_of_le hs with rfl | hgt'
          · simp [φ']
          · simp [φ', not_le.2 hgt']
      refine ⟨φ, hφ_cont, ?_, by simp [φ, hε₂_pos.le, hμ0], ?_, ?_, ?_, ?_⟩
      · rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
          contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
        refine ⟨fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt,
          fun h ↦ by simp at h, ?_⟩
        rw [Nat.cast_zero, contDiffOn_zero]
        exact hφ'_cont.congr fun t ht ↦ by
          rw [derivWithin_of_isOpen isOpen_Ioi ht, (hφ_deriv t ht).deriv]
      · intro x hx y hy hxy
        have hx_nn : 0 ≤ x := hx
        have hy_nn : 0 ≤ y := hy
        by_cases hy_le : y ≤ ε₂
        · simp only [φ, hy_le, show x ≤ ε₂ from hxy.le.trans hy_le, ↓reduceIte]
          exact mul_lt_mul_of_pos_left
            (hμ_smono_icc2 ⟨hx_nn, hxy.le.trans hy_le⟩ ⟨hy_nn, hy_le⟩ hxy) hC₀_pos
        · push Not at hy_le
          by_cases hx_le : x ≤ ε₂
          · have hx_lt_y : μ x ≤ μ ε₂ := by
              rcases eq_or_lt_of_le hx_le with rfl | hx_lt
              · exact le_rfl
              · exact (hμ_smono_icc2 ⟨hx_nn, hx_le⟩ (right_mem_Icc.2 hε₂_pos.le) hx_lt).le
            simp only [φ, hx_le, ↓reduceIte, not_le.2 hy_le]
            refine mul_lt_mul_of_pos_left ?_ hC₀_pos
            nlinarith [sub_pos.2 hy_le]
          · push Not at hx_le
            simp only [φ, not_le.2 hx_le, not_le.2 hy_le, ↓reduceIte]
            refine mul_lt_mul_of_pos_left ?_ hC₀_pos
            nlinarith
      · refine concaveOn_Ici_of_antitoneOn_deriv hφ_cont hφ_deriv fun s hs t ht hst ↦ ?_
        dsimp only [φ']
        by_cases hs_le : s ≤ ε₂ <;> by_cases ht_le : t ≤ ε₂ <;>
          simp only [hs_le, ht_le, ↓reduceIte]
        · exact mul_le_mul_of_nonneg_left
            (hμ'_anti_all ⟨hs, hs_le.trans_lt hε₂_lt_t₂1⟩ ⟨ht, ht_le.trans_lt hε₂_lt_t₂1⟩ hst)
            hC₀_pos.le
        · exact mul_le_mul_of_nonneg_left
            (hμ'_anti_all ⟨hs, hs_le.trans_lt hε₂_lt_t₂1⟩ ⟨hε₂_pos, hε₂_lt_t₂1⟩ hs_le) hC₀_pos.le
        · exact False.elim (hs_le (hst.trans ht_le))
        · exact le_rfl
      · let U₁ : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0 ∧ t 0 ≤ ε₂}
        let U₂ : Set (Fin 1 → ℝ) := {t | ε₂ < t 0}
        have hU₁ : D.IsDefinable U₁ :=
          (Real.OMinimalStructure.IsDefinable.const_le_coord D 0 0).inter
            (Real.OMinimalStructure.IsDefinable.coord_le_const D 0 ε₂)
        have hU₂ : D.IsDefinable U₂ := Real.OMinimalStructure.IsDefinable.const_lt_coord D ε₂ 0
        have hf₁ : D.IsDefinableFun U₁ (fun t ↦ C₀ * μ (t 0)) :=
          (Real.OMinimalStructure.IsDefinableFun.const hU₁ C₀).mul
            (hμ_def.mono hU₁ fun _ ht ↦ ⟨ht.1, ht.2.trans hε₂_le_T⟩)
        have hf₂ : D.IsDefinableFun U₂ (fun t ↦ C₀ * (μ ε₂ + deriv μ ε₂ * (t 0 - ε₂))) :=
          (Real.OMinimalStructure.IsDefinableFun.const hU₂ C₀).mul
            ((Real.OMinimalStructure.IsDefinableFun.const hU₂ (μ ε₂)).add
              ((Real.OMinimalStructure.IsDefinableFun.const hU₂ (deriv μ ε₂)).mul
                ((Real.OMinimalStructure.IsDefinableFun.proj hU₂ 0).sub
                  (Real.OMinimalStructure.IsDefinableFun.const hU₂ ε₂))))
        have hunion : U₁ ∪ U₂ = {t : Fin 1 → ℝ | 0 ≤ t 0} := by
          ext t; simp only [mem_union, mem_ofPred_eq, U₁, U₂]
          exact ⟨fun h ↦ h.elim And.left (fun hgt ↦ hε₂_pos.le.trans hgt.le),
            fun h0 ↦ (le_or_gt (t 0) ε₂).imp (⟨h0, ·⟩) id⟩
        rw [← hunion]
        exact Real.OMinimalStructure.IsDefinableFun.glue hf₁ hf₂
          (fun _ ht ↦ by simp [φ, ht.2])
          (fun _ ht ↦ by
            have hgt : ε₂ < _ := ht.1
            simp [φ, not_le.2 hgt])
      · intro x hx htop
        have ht_nn : 0 ≤ (h x).toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_zero, EReal.coe_toReal htop (hh_def.1 x)]
          exact hh_nn x hx
        by_cases ht_le : (h x).toReal ≤ ε₂
        · simp only [φ, ht_le, ↓reduceIte]
          have hg_le : g x ≤ μ (h x).toReal :=
            hg_le_μ x hx (h x).toReal ⟨ht_nn, ht_le.trans hε₂_le_T⟩
              (EReal.coe_toReal htop (hh_def.1 x)).symm
          exact hg_le.trans (le_mul_of_one_le_left
            (hμ_nn _ ⟨ht_nn, ht_le.trans hε₂_le_T⟩) hC₀_ge1)
        · push Not at ht_le
          simp only [φ, not_le.2 ht_le, ↓reduceIte]
          have hM1 : g x ≤ M + 1 := by linarith [hg_le_M x hx]
          have hC₀_ge : (M + 1) / μ ε₂ ≤ C₀ := le_max_right _ _
          have h1 : M + 1 ≤ C₀ * μ ε₂ := by
            have hmul := mul_le_mul_of_nonneg_right hC₀_ge hμ_ε₂_pos.le
            rwa [div_mul_cancel₀ _ hμ_ε₂_pos.ne'] at hmul
          have htail : 0 ≤ C₀ * (deriv μ ε₂ * ((h x).toReal - ε₂)) := by
            have hd := sub_pos.2 ht_le
            positivity
          linarith
    rcases hμ'_reg with ⟨C', hC'⟩ | hμ'_smono | hμ'_santi
    · exact hconcave_branch fun s hs t ht _ ↦ by
        rw [hC' s hs, hC' t ht]
    · have hμ'_mono2 : MonotoneOn (deriv μ) (Set.Ioo 0 ε₂) := fun s hs t ht hst ↦
        hμ'_smono.monotoneOn ⟨hs.1, hs.2.trans hε₂_lt_t₂1⟩ ⟨ht.1, ht.2.trans hε₂_lt_t₂1⟩ hst
      have hμ_conv2 : ConvexOn ℝ (Set.Icc 0 ε₂) μ :=
        convexOn_Icc_of_monotoneOn_deriv hε₂_pos
          (hμ_cont_Icc1.mono (Icc_subset_Icc_right hε₂_lt_ε₁.le)) hμ_deriv_ioo2 hμ'_mono2
      let S_slope : ℝ := max (μ ε₂ / ε₂) ((M + 1) / ε₂)
      have hS_pos : 0 < S_slope := lt_of_lt_of_le (div_pos hμ_ε₂_pos hε₂_pos) (le_max_left _ _)
      obtain ⟨φ, h1, h2, h3, h4, h5, h6, hlin⟩ := hlinear_witness S_slope hS_pos
      refine ⟨φ, h1, h2, h3, h4, h5, h6, fun x hx htop ↦ ?_⟩
      rw [hlin]
      have ht_nn : 0 ≤ (h x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_zero, EReal.coe_toReal htop (hh_def.1 x)]
        exact hh_nn x hx
      by_cases ht_le : (h x).toReal ≤ ε₂
      · have hg_le : g x ≤ μ (h x).toReal :=
          hg_le_μ x hx (h x).toReal ⟨ht_nn, ht_le.trans hε₂_le_T⟩
            (EReal.coe_toReal htop (hh_def.1 x)).symm
        let b : ℝ := (h x).toReal / ε₂
        let a : ℝ := 1 - b
        have hb_nn : 0 ≤ b := div_nonneg ht_nn hε₂_pos.le
        have ha_nn : 0 ≤ a := by
          dsimp only [a, b]; rw [sub_nonneg, div_le_one hε₂_pos]; exact ht_le
        have hconv_at := hμ_conv2.2 (left_mem_Icc.2 hε₂_pos.le) (right_mem_Icc.2 hε₂_pos.le)
          ha_nn hb_nn (by ring)
        have hcomb : a • (0 : ℝ) + b • ε₂ = (h x).toReal := by
          simp only [smul_eq_mul, mul_zero, zero_add, b]
          exact div_mul_cancel₀ _ hε₂_pos.ne'
        rw [hcomb, hμ0] at hconv_at
        simp only [smul_eq_mul, mul_zero, zero_add, b] at hconv_at
        have hslope_le : μ ε₂ / ε₂ ≤ S_slope := le_max_left _ _
        have hμ_le_lin : (h x).toReal / ε₂ * μ ε₂ ≤ S_slope * (h x).toReal := by
          calc (h x).toReal / ε₂ * μ ε₂ = (μ ε₂ / ε₂) * (h x).toReal := by ring
            _ ≤ S_slope * (h x).toReal := mul_le_mul_of_nonneg_right hslope_le ht_nn
        exact hg_le.trans (hconv_at.trans hμ_le_lin)
      · push Not at ht_le
        have hM1 : g x ≤ M + 1 := by linarith [hg_le_M x hx]
        have hslope_le : (M + 1) / ε₂ ≤ S_slope := le_max_right _ _
        have hdiv : (M + 1) / ε₂ * ε₂ = M + 1 := div_mul_cancel₀ _ hε₂_pos.ne'
        nlinarith [show 0 < (M + 1) / ε₂ by positivity]
    · exact hconcave_branch hμ'_santi.antitoneOn
  · have hlim_0 : Tendsto μ (𝓝[>] 0) (𝓝 0) := by
      have hcont_sub : ContinuousWithinAt μ (Set.Icc 0 ε₀) 0 :=
        hμ_cont0.mono (Icc_subset_Icc_right hε₀_le_T)
      rw [ContinuousWithinAt, hμ0] at hcont_sub
      refine hcont_sub.mono_left (nhdsWithin_le_iff.2 ?_)
      exact Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε₀_pos)))
        fun s ⟨hs0, hslt⟩ ↦ ⟨hs0.le, hslt.le⟩
    have hgt_ev : ∀ᶠ s in 𝓝[>] 0, μ (ε₁ / 2) < μ s :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hε₁_pos)) fun s hs ↦
        hμ_santi_ioo ⟨hs.1, hs.2.trans ((half_lt_self hε₁_pos).trans hε₁_lt_ε₀)⟩
          ⟨half_pos hε₁_pos, (half_lt_self hε₁_pos).trans hε₁_lt_ε₀⟩ hs.2
    have hhalf_le0 : μ (ε₁ / 2) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_0 (hgt_ev.mono fun _ h ↦ h.le)
    have hhalf := hμ_santi_ioo ⟨half_pos hε₁_pos, (half_lt_self hε₁_pos).trans hε₁_lt_ε₀⟩
      ⟨hε₁_pos, hε₁_lt_ε₀⟩ (half_lt_self hε₁_pos)
    linarith [hμ_nn ε₁ ⟨hε₁_pos.le, hε₁_le_T⟩]

/-- Any function `φ : ℝ → ℝ` satisfying the conclusion of Proposition 3.4 (`ContinuousOn φ [0, ∞)`,
`ContDiffOn ℝ 1 φ (0, ∞)`, `φ 0 = 0`, `StrictMonoOn φ [0, ∞)`, `ConcaveOn ℝ [0, ∞) φ`) is a
global desingularizing function `IsDesingularizingFun ⊤ φ`. -/
theorem isDesingularizingFun_top_of_prop3_4 {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici 0)) (hcd : ContDiffOn ℝ 1 φ (Set.Ioi 0))
    (h0 : φ 0 = 0) (hsmono : StrictMonoOn φ (Set.Ici 0))
    (hconc : ConcaveOn ℝ (Set.Ici 0) φ) :
    IsDesingularizingFun ⊤ φ := by
  refine ⟨by simp, h0, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · exact hcont.mono fun s hs ↦ hs.1
  · exact hcd.mono fun s hs ↦ hs.1
  · rw [desingIco_top]
    exact hconc
  · rw [desingIoo_top] at ht
    have ht_pos : 0 < t := ht
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (lt_add_one t)
      (hcont.mono (Icc_subset_Ici_iff (lt_add_one t).le |>.2 ht_pos.le))
      (fun s hs ↦ ((hcd.differentiableOn one_ne_zero) s (ht_pos.trans hs.1)).differentiableAt
        (isOpen_Ioi.mem_nhds (ht_pos.trans hs.1)) |>.hasDerivAt)
    have hanti : AntitoneOn (deriv φ) (Set.Ioi 0) :=
      (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv
        (fun s hs ↦ ((hcd.differentiableOn one_ne_zero) s hs).differentiableAt
          (isOpen_Ioi.mem_nhds hs))
    have hc_le : deriv φ c ≤ deriv φ t := hanti ht_pos (ht_pos.trans hc.1) hc.1.le
    rw [hslope] at hc_le
    have hpos : 0 < (φ (t + 1) - φ t) / ((t + 1) - t) :=
      div_pos (sub_pos.2 (hsmono ht_pos.le (ht_pos.le.trans (lt_add_one t).le) (lt_add_one t)))
        (by linarith)
    exact hpos.trans_le hc_le

end Papers.arxiv_2310_03947

end
