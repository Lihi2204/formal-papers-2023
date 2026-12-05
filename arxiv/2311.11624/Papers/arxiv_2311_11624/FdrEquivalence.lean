module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.FineShape
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FdrComposition
public import Papers.arxiv_2311_11624.FdrCylinderBoundary

import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Characterization of FDR-Embeddings as Fine Shape Equivalences

This module formalizes §3 Part 2b (Theorem 3.15 `WC_is_fdr` and Corollary 3.16 `WC_is_fdr_cor`) of
Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*
(`arXiv:2311.11624`, `fSh_frac.tex`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Theorem 3.15** (`isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv`): for any
  continuous map `i : C(A, X)` between metrizable spaces, `IsFdrEmbedding i ↔
  Topology.IsClosedEmbedding i ∧ IsFineShapeEquiv i`.
- **Corollary 3.16(1)–(3)** (`IsFdrEmbedding.of_homotopic`, `isFdrEmbedding_two_of_three`,
  `IsFdrEmbedding.of_retract`): homotopy invariance, 2-out-of-3 for closed embeddings, and
  closure under retracts.

## Source correspondence

- `fSh_frac.tex:1275-1278, 1310-1371` (Thm. 3.15 `WC_is_fdr`):
  `isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv`
- `fSh_frac.tex:1280-1289` (Cor. 3.16 `WC_is_fdr_cor`):
  `IsFdrEmbedding.of_homotopic`, `isFdrEmbedding_two_of_three`, `IsFdrEmbedding.of_retract`
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

section Helpers

private noncomputable def twoPhaseHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(X × unitInterval, Y)) (hmid : ∀ x : X, H₁ (x, 1) = H₂ (x, 0)) :
    C(X × unitInterval, Y) :=
  let dbl : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩,
      ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _⟩
  let shf : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩,
      ((continuous_const.mul continuous_subtype_val).sub continuous_const |>.max
        continuous_const).subtype_mk _⟩
  ⟨fun p ↦ if (p.2 : ℝ) ≤ 1 / 2 then H₁ (p.1, dbl p.2) else H₂ (p.1, shf p.2),
    (H₁.continuous.comp (continuous_fst.prodMk (dbl.continuous.comp continuous_snd))).if_le
      (H₂.continuous.comp (continuous_fst.prodMk (shf.continuous.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ by
        have hd : dbl p.2 = 1 := Subtype.ext (by simp [dbl, hp])
        have hs : shf p.2 = 0 := Subtype.ext (by simp [shf, hp])
        change H₁ (p.1, dbl p.2) = H₂ (p.1, shf p.2)
        rw [hd, hs, hmid]⟩

private lemma twoPhaseHomotopy_of_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(X × unitInterval, Y)) (hmid : ∀ x : X, H₁ (x, 1) = H₂ (x, 0))
    (x : X) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    twoPhaseHomotopy H₁ H₂ hmid (x, t) =
      H₁ (x, ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩) := by
  dsimp only [twoPhaseHomotopy, ContinuousMap.coe_mk]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact congrArg (fun s ↦ H₁ (x, s)) (Subtype.ext (min_eq_left (by linarith)))

private lemma twoPhaseHomotopy_of_ge {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(X × unitInterval, Y)) (hmid : ∀ x : X, H₁ (x, 1) = H₂ (x, 0))
    (x : X) {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    twoPhaseHomotopy H₁ H₂ hmid (x, t) =
      H₂ (x, ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩) := by
  dsimp only [twoPhaseHomotopy, ContinuousMap.coe_mk]
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm hle ht
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hd1 : (⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one,
        min_le_right _ _⟩ : unitInterval) = 1 := Subtype.ext (by simp [hhalf])
    have hs0 : (⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ : unitInterval) = 0 :=
      Subtype.ext (by simp [hhalf])
    rw [hd1, hs0, hmid]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    exact congrArg (fun s ↦ H₂ (x, s)) (Subtype.ext (max_eq_left (by linarith)))

private lemma twoPhaseHomotopy_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(X × unitInterval, Y)) (hmid : ∀ x : X, H₁ (x, 1) = H₂ (x, 0)) (x : X) :
    twoPhaseHomotopy H₁ H₂ hmid (x, 0) = H₁ (x, 0) := by
  rw [twoPhaseHomotopy_of_le H₁ H₂ hmid x (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
  exact congrArg (fun s ↦ H₁ (x, s)) (Subtype.ext (by norm_num))

private lemma twoPhaseHomotopy_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(X × unitInterval, Y)) (hmid : ∀ x : X, H₁ (x, 1) = H₂ (x, 0)) (x : X) :
    twoPhaseHomotopy H₁ H₂ hmid (x, 1) = H₂ (x, 1) := by
  rw [twoPhaseHomotopy_of_ge H₁ H₂ hmid x (by norm_num : 1 / 2 ≤ ((1 : unitInterval) : ℝ))]
  exact congrArg (fun s ↦ H₂ (x, s)) (Subtype.ext (by norm_num))

private lemma twoPhase_approaching {M : Type*} [TopologicalSpace M] {X : Set M}
    (H₁ H₂ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ))) (hmid : ∀ m : ↥(Xᶜ), H₁ (m, 1) = H₂ (m, 0))
    (hH₁ : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (H₁ (m (ns k), t (ns k)) : M)) atTop (𝓝 y))
    (hH₂ : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (H₂ (m (ns k), t (ns k)) : M)) atTop (𝓝 y)) :
    ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (twoPhaseHomotopy H₁ H₂ hmid (m (ns k), t (ns k)) : M)) atTop (𝓝 y) := by
  intro m t x hx hm
  by_cases hfreq : ∃ᶠ k in atTop, (t k : ℝ) ≤ 1 / 2
  · obtain ⟨ns₁, hns₁, hle⟩ := extraction_of_frequently_atTop hfreq
    let t₁ : ℕ → unitInterval := fun k ↦
      ⟨2 * (t (ns₁ k) : ℝ), by linarith [(t (ns₁ k)).2.1], by linarith [hle k]⟩
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ := hH₁ (m ∘ ns₁) t₁ x hx (hm.comp hns₁.tendsto_atTop)
    refine ⟨y, hy, ns₁ ∘ ns₂, hns₁.comp hns₂, hy_lim.congr fun k ↦ ?_⟩
    exact congrArg Subtype.val
      (twoPhaseHomotopy_of_le H₁ H₂ hmid (m (ns₁ (ns₂ k))) (hle (ns₂ k))).symm
  · have hfreq₂ : ∃ᶠ k in atTop, 1 / 2 ≤ (t k : ℝ) := by
      rw [not_frequently] at hfreq
      exact (hfreq.mono fun _ hk ↦ (not_le.mp hk).le).frequently
    obtain ⟨ns₁, hns₁, hge⟩ := extraction_of_frequently_atTop hfreq₂
    let t₂ : ℕ → unitInterval := fun k ↦
      ⟨2 * (t (ns₁ k) : ℝ) - 1, by linarith [hge k], by linarith [(t (ns₁ k)).2.2]⟩
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ := hH₂ (m ∘ ns₁) t₂ x hx (hm.comp hns₁.tendsto_atTop)
    refine ⟨y, hy, ns₁ ∘ ns₂, hns₁.comp hns₂, hy_lim.congr fun k ↦ ?_⟩
    exact congrArg Subtype.val
      (twoPhaseHomotopy_of_ge H₁ H₂ hmid (m (ns₁ (ns₂ k))) (hge (ns₂ k))).symm

section RelCylCubeRetract
open ScaledRelativeCylinder hiding ext
variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
  {f : C(L, M)} {h : C(L, unitInterval)}

private noncomputable def scaledCylLeft' (z : ScaledRelativeCylinder f h) : Option L :=
  match z.toCylinder.toJoin with
  | MetrizableJoin.right _ => none
  | MetrizableJoin.left l => some l | MetrizableJoin.mid l _ _ => some l
private lemma scaledCylLeft'_mkBase (n : M) :
    scaledCylLeft' (mkBase (f := f) (h := h) n) = none := by
  simp [scaledCylLeft', MetrizableCylinder.toJoin_mkBase]
private lemma scaledCylLeft'_mkCyl {l : L} (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)) :
    scaledCylLeft' (mkCyl (f := f) (h := h) s hs) = some l := by
  dsimp [scaledCylLeft']; rw [toCylinder_mkCyl]
  by_cases hs1 : s.1 < 1
  · rw [MetrizableCylinder.toJoin_mkCyl_of_lt hs1]
  · rw [MetrizableCylinder.mkCyl_of_eq_one l (le_antisymm (mem_Ioc.mp s.2).2 (not_lt.mp hs1)),
      MetrizableCylinder.toJoin_mkTop]

private noncomputable def scaledRatio' (z : ScaledRelativeCylinder f h) : unitInterval :=
  (scaledCylLeft' z).elim 0 fun l ↦ ⟨min ((z.toCylinder.height : ℝ) / (h l : ℝ)) 1,
    le_min (div_nonneg z.toCylinder.height.2.1 (h l).2.1) zero_le_one, min_le_right _ _⟩
private lemma scaledRatio'_mkBase (n : M) : scaledRatio' (mkBase (f := f) (h := h) n) = 0 := by
  rw [scaledRatio', scaledCylLeft'_mkBase]; rfl
private lemma scaledRatio'_mkCyl {l : L} (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)) :
    have hp : 0 < (h l : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs
    scaledRatio' (mkCyl (f := f) (h := h) s hs) =
      ⟨s.1 / (h l : ℝ), div_nonneg (mem_Ioc.mp s.2).1.le hp.le, (div_le_one hp).mpr hs⟩ := by
  intro hp; rw [scaledRatio', scaledCylLeft'_mkCyl]
  exact Subtype.ext (by simp [min_eq_left ((div_le_one hp).mpr hs)])
private lemma scaledRelCyl_mkPair_scaledRatio' {l : L} (s : Set.Ioc (0 : ℝ) 1)
    (hs : s.1 ≤ (h l : ℝ)) :
    mkPair (f := f) (h := h) l (scaledRatio' (mkCyl (f := f) (h := h) s hs)) = mkCyl s hs := by
  have hm : ((scaledRatio' (mkCyl (f := f) (h := h) s hs) * h l : unitInterval) : ℝ) = s.1 := by
    rw [Icc.coe_mul, scaledRatio'_mkCyl]
    exact div_mul_cancel₀ s.1 (lt_of_lt_of_le (mem_Ioc.mp s.2).1 hs).ne'
  exact ScaledRelativeCylinder.ext <| by
    rw [toCylinder_mkPair, toCylinder_mkCyl,
      MetrizableCylinder.mkPair_of_pos l (hm.symm ▸ (mem_Ioc.mp s.2).1)]
    exact congrArg (MetrizableCylinder.mkCyl l) (Subtype.ext hm)

private noncomputable def cubeProjMu (r s v : unitInterval) : ℝ :=
  max (r : ℝ) (max |2 * (s : ℝ) - 1| (1 - (v : ℝ) / 2))
private lemma cubeProjMu_ge_half (r s v : unitInterval) : 1 / 2 ≤ cubeProjMu r s v :=
  le_trans (by linarith [v.2.2]) (le_trans (le_max_right _ _) (le_max_right _ _))
private lemma cubeProjMu_le_one (r s v : unitInterval) : cubeProjMu r s v ≤ 1 :=
  max_le r.2.2 <| max_le (abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
    (by linarith [v.2.1])
private lemma cubeProjMu_pos (r s v : unitInterval) : 0 < cubeProjMu r s v :=
  lt_of_lt_of_le (by norm_num) (cubeProjMu_ge_half r s v)
private lemma cubeProjMu_eq_one_of {r s v : unitInterval}
    (h4 : r = 1 ∨ s = 0 ∨ s = 1 ∨ v = 0) : cubeProjMu r s v = 1 := by
  refine le_antisymm (cubeProjMu_le_one r s v) ?_
  rcases h4 with rfl | rfl | rfl | rfl
  · exact le_max_left _ _
  · exact le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))

private noncomputable def cubeProjTriplet (r s v : unitInterval) :
    unitInterval × unitInterval × unitInterval :=
  let μ := cubeProjMu r s v
  have hμ : 0 < μ := cubeProjMu_pos r s v
  have hrμ : (r : ℝ) ≤ μ := le_max_left _ _
  have hsμ : |2 * (s : ℝ) - 1| ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hvμ : 1 - (v : ℝ) / 2 ≤ μ := le_trans (le_max_right _ _) (le_max_right _ _)
  have ha : -((1 : ℝ) / 2) ≤ ((s : ℝ) - 1 / 2) / μ ∧ ((s : ℝ) - 1 / 2) / μ ≤ 1 / 2 := by
    have habs : |(2 : ℝ)| * |(s : ℝ) - 1 / 2| = |2 * (s : ℝ) - 1| := by
      rw [← abs_mul, show (2 : ℝ) * ((s : ℝ) - 1 / 2) = 2 * (s : ℝ) - 1 by ring]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    have hhalf : |(s : ℝ) - 1 / 2| / μ ≤ 1 / 2 := (div_le_iff₀ hμ).mpr (by linarith)
    rw [← abs_of_pos hμ, ← abs_div] at hhalf; exact abs_le.mp hhalf
  (⟨(r : ℝ) / μ, div_nonneg r.2.1 hμ.le, (div_le_one hμ).mpr hrμ⟩,
   ⟨1 / 2 + ((s : ℝ) - 1 / 2) / μ, by linarith [ha.1], by linarith [ha.2]⟩,
   ⟨2 - (2 - (v : ℝ)) / μ,
      by have : (2 - (v : ℝ)) / 2 ≤ μ := by linarith
         rw [sub_nonneg, div_le_iff₀ hμ]; linarith,
      by have hle1 : μ ≤ 1 := cubeProjMu_le_one r s v
         have hge : 2 - (v : ℝ) ≤ (2 - (v : ℝ)) / μ :=
           (le_div_iff₀ hμ).mpr (mul_le_of_le_one_right (by linarith [v.2.2]) hle1)
         linarith [v.2.1, v.2.2]⟩)

private lemma continuous_cubeProjTriplet :
    Continuous fun q : unitInterval × unitInterval × unitInterval ↦
      cubeProjTriplet q.1 q.2.1 q.2.2 := by
  have hμ_cont : Continuous fun q : unitInterval × unitInterval × unitInterval ↦
      cubeProjMu q.1 q.2.1 q.2.2 := by
    unfold cubeProjMu; fun_prop
  have hμ_ne : ∀ q : unitInterval × unitInterval × unitInterval,
      cubeProjMu q.1 q.2.1 q.2.2 ≠ 0 := fun q ↦ (cubeProjMu_pos q.1 q.2.1 q.2.2).ne'
  refine (Continuous.subtype_mk ?_ _).prodMk ((Continuous.subtype_mk ?_ _).prodMk
    (Continuous.subtype_mk ?_ _))
  · exact (continuous_subtype_val.comp continuous_fst).div hμ_cont hμ_ne
  · exact continuous_const.add (((continuous_subtype_val.comp (continuous_fst.comp
      continuous_snd)).sub continuous_const).div hμ_cont hμ_ne)
  · exact continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).div hμ_cont hμ_ne)

private lemma cubeProjTriplet_mem {r s v : unitInterval} :
    let q := cubeProjTriplet r s v
    q.1 = 1 ∨ q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 0 := by
  dsimp only [cubeProjTriplet, cubeProjMu]
  set m₂ := max |2 * (s : ℝ) - 1| (1 - (v : ℝ) / 2)
  rcases le_total (r : ℝ) m₂ with hrm | hmr
  · rcases le_total |2 * (s : ℝ) - 1| (1 - (v : ℝ) / 2) with hsv | hvs
    · have hμ : max (r : ℝ) m₂ = 1 - (v : ℝ) / 2 := by
        rw [max_eq_right hrm]; exact max_eq_right hsv
      right; right; right; apply Subtype.ext; dsimp only [Icc.coe_zero]
      rw [hμ]; field_simp [(by linarith [v.2.2] : (2 : ℝ) - (v : ℝ) ≠ 0)]; ring
    · have hμ : max (r : ℝ) m₂ = |2 * (s : ℝ) - 1| := by
        rw [max_eq_right hrm]; exact max_eq_left hvs
      have hpos : 0 < |2 * (s : ℝ) - 1| := by
        rw [← hμ]; exact cubeProjMu_pos r s v
      rcases le_or_gt (0 : ℝ) (2 * (s : ℝ) - 1) with hs_ge | hs_lt
      · right; right; left; apply Subtype.ext; dsimp only [Icc.coe_one]
        rw [hμ, abs_of_nonneg hs_ge]
        have hne : 2 * (s : ℝ) - 1 ≠ 0 := by rw [← abs_of_nonneg hs_ge]; exact hpos.ne'
        field_simp [hne]; ring
      · right; left; apply Subtype.ext; dsimp only [Icc.coe_zero]
        rw [hμ, abs_of_neg hs_lt]
        have hne : 2 * (s : ℝ) - 1 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hpos; exact lt_irrefl 0 hpos
        field_simp [hne]; ring
  · have hμ : max (r : ℝ) m₂ = (r : ℝ) := max_eq_left hmr
    left; apply Subtype.ext; dsimp only [Icc.coe_one]; rw [hμ]
    exact div_self (by rw [← hμ]; exact (cubeProjMu_pos r s v).ne')

private lemma cubeProjTriplet_eq_self {r s v : unitInterval}
    (h4 : r = 1 ∨ s = 0 ∨ s = 1 ∨ v = 0) : cubeProjTriplet r s v = (r, s, v) := by
  have hμ : cubeProjMu r s v = 1 := cubeProjMu_eq_one_of h4
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · dsimp [cubeProjTriplet]; rw [hμ, div_one]
  · dsimp [cubeProjTriplet]; rw [hμ, div_one]; ring
  · dsimp [cubeProjTriplet]; rw [hμ, div_one]; ring

private noncomputable def cubeRelCylRaw (z : ScaledRelativeCylinder f h) (s v : unitInterval) :
    ScaledRelativeCylinder f h × unitInterval × unitInterval :=
  let q := cubeProjTriplet (scaledRatio' z) s v
  ((scaledCylLeft' z).elim z fun l ↦ mkPair l q.1, q.2.1, q.2.2)

private lemma cubeRelCylRaw_mkBase (n : M) (s v : unitInterval) :
    cubeRelCylRaw (mkBase (f := f) (h := h) n) s v =
      (mkBase n, (cubeProjTriplet 0 s v).2.1, (cubeProjTriplet 0 s v).2.2) := by
  rw [cubeRelCylRaw, scaledCylLeft'_mkBase, scaledRatio'_mkBase]; rfl

private lemma cubeRelCylRaw_mkCyl {l : L} (s₀ : Set.Ioc (0 : ℝ) 1) (hs₀ : s₀.1 ≤ (h l : ℝ))
    (s v : unitInterval) :
    let q := cubeProjTriplet (scaledRatio' (mkCyl (f := f) (h := h) s₀ hs₀)) s v
    cubeRelCylRaw (mkCyl (f := f) (h := h) s₀ hs₀) s v = (mkPair l q.1, q.2.1, q.2.2) := by
  rw [cubeRelCylRaw, scaledCylLeft'_mkCyl]; rfl

private lemma cubeRelCylRaw_snd (z : ScaledRelativeCylinder f h) (s v : unitInterval) :
    (cubeRelCylRaw z s v).2 = (cubeProjTriplet (scaledRatio' z) s v).2 := by
  induction z using ind with
  | base n => rw [cubeRelCylRaw_mkBase, scaledRatio'_mkBase]
  | cyl l s₀ hs₀ => rw [cubeRelCylRaw_mkCyl]

private lemma exists_strictMono_mem_of_infinite' {S : Set ℕ} (hS : S.Infinite) :
    ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j, μ j ∈ S :=
  let hex (N : ℕ) := hS.exists_gt N
  let μ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  ⟨μ, strictMono_nat_of_lt_succ fun j ↦
      (Nat.lt_succ_self (μ j)).trans (hex (μ j + 1)).choose_spec.2,
    fun j ↦ by cases j <;> exact (hex _).choose_spec.1⟩

private lemma scaledRelCyl_notMem_range_mkBase' {f : C(L, M)} {h : C(L, unitInterval)}
    {z : ScaledRelativeCylinder f h} (hz : z ∉ Set.range (mkBase (f := f) (h := h))) :
    ∃ (l : L) (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)), z = mkCyl s hs := by
  induction z using ind with
  | cyl l s hs => exact ⟨l, s, hs, rfl⟩
  | base n => exact (hz ⟨n, rfl⟩).elim

section
variable [MetrizableSpace L] [MetrizableSpace M]

private lemma cubeRelCylRaw_mem_compl (X : Set M) {z : ScaledRelativeCylinder f h}
    (hz : z ∈ (mkBase (f := f) (h := h) '' X)ᶜ) (s v : unitInterval) :
    (cubeRelCylRaw z s v).1 ∈ (mkBase (f := f) (h := h) '' X)ᶜ := by
  induction z using ind with
  | base n => rw [cubeRelCylRaw_mkBase]; exact hz
  | cyl l s₀ hs₀ =>
    rw [cubeRelCylRaw_mkCyl]; rintro ⟨y, -, heq⟩; dsimp only at heq
    have hht := congrArg (height f h) heq.symm
    rw [height_mkPair, height_mkBase, mul_eq_zero] at hht
    have hp : 0 < (h l : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s₀.2).1 hs₀
    have hpos_r : (0 : ℝ) < (scaledRatio' (mkCyl (f := f) (h := h) s₀ hs₀) : ℝ) := by
      rw [scaledRatio'_mkCyl]; exact div_pos (mem_Ioc.mp s₀.2).1 hp
    rcases hht with hr0 | hh0
    · have h0' := congrArg Subtype.val hr0
      dsimp [cubeProjTriplet] at h0'
      rw [div_eq_zero_iff] at h0'
      exact h0'.elim (fun h1 ↦ hpos_r.ne' h1)
        fun h2 ↦ (cubeProjMu_pos _ s v).ne' h2
    · exact hp.ne' (congrArg Subtype.val hh0)

private lemma cubeRelCylRaw_proj_and_height (z : ScaledRelativeCylinder f h) (s v : unitInterval) :
    proj f h (cubeRelCylRaw z s v).1 = proj f h z ∧
    (height f h (cubeRelCylRaw z s v).1 : ℝ) ≤ 2 * (height f h z : ℝ) := by
  induction z using ind with
  | base n => simp [cubeRelCylRaw_mkBase]
  | cyl l s₀ hs₀ =>
    simp only [cubeRelCylRaw_mkCyl, proj_mkPair, proj_mkCyl, height_mkPair, coe_height_mkCyl,
      Icc.coe_mul]
    refine ⟨trivial, ?_⟩
    dsimp only [cubeProjTriplet]
    let r₀ := scaledRatio' (mkCyl (f := f) (h := h) s₀ hs₀)
    have hr₀ : (r₀ : ℝ) = s₀.1 / (h l : ℝ) := by dsimp [r₀]; rw [scaledRatio'_mkCyl]
    have hμ : 1 / 2 ≤ cubeProjMu r₀ s v := cubeProjMu_ge_half _ s v
    have hp : 0 < (h l : ℝ) := lt_of_lt_of_le (mem_Ioc.mp s₀.2).1 hs₀
    have hle : (r₀ : ℝ) / cubeProjMu r₀ s v ≤ 2 * (r₀ : ℝ) :=
      (div_le_iff₀ (cubeProjMu_pos _ s v)).mpr (by nlinarith [r₀.2.1])
    calc ((r₀ : ℝ) / cubeProjMu r₀ s v) * (h l : ℝ)
        ≤ (2 * (r₀ : ℝ)) * (h l : ℝ) := mul_le_mul_of_nonneg_right hle (h l).2.1
      _ = 2 * s₀.1 := by rw [hr₀]; field_simp [hp.ne']

private lemma tendsto_cubeRelCylRaw_fst_mkBase {w : ℕ → ScaledRelativeCylinder f h}
    (s v : ℕ → unitInterval) {n : M} (hw : Tendsto w atTop (𝓝 (mkBase n))) :
    Tendsto (fun k ↦ (cubeRelCylRaw (w k) (s k) (v k)).1) atTop (𝓝 (mkBase n)) := by
  rw [isEmbedding_toCylinder.tendsto_nhds_iff, toCylinder_mkBase,
    MetrizableCylinder.tendsto_mkBase_iff_seq] at hw ⊢
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hw.1)
      (fun k ↦ ((cubeRelCylRaw (w k) (s k) (v k)).1.toCylinder.height).2.1)
      (fun k ↦ by simpa [height_apply] using (cubeRelCylRaw_proj_and_height (w k) (s k) (v k)).2),
    hw.2.congr fun k ↦ by
      simpa [proj_apply] using (cubeRelCylRaw_proj_and_height (w k) (s k) (v k)).1.symm⟩

private lemma continuous_cubeRelCylRaw (f : C(L, M)) {A : Set L} {X : Set M}
    (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)} (hh : IsCoerciveScale f A h) :
    let X_R : Set (ScaledRelativeCylinder f h) := mkBase '' X
    Continuous fun q : (↥(X_Rᶜ) × unitInterval) × unitInterval ↦
      cubeRelCylRaw q.1.1.1 q.1.2 q.2 := by
  refine SeqContinuous.continuous fun seq ⟨⟨⟨z, hz⟩, s₀⟩, v₀⟩ hseq ↦ ?_
  rw [nhds_prod_eq] at hseq
  have h1 := hseq.fst; rw [nhds_prod_eq] at h1
  have hw := continuous_subtype_val.continuousAt.tendsto.comp h1.fst
  have hs := h1.snd; have hv := hseq.snd
  induction z using ind with
  | base n =>
    have hn : n ∉ X := fun hx ↦ hz ⟨n, hx, rfl⟩
    rw [cubeRelCylRaw_mkBase]; refine (tendsto_cubeRelCylRaw_fst_mkBase _ _ hw).prodMk_nhds ?_
    have hα0 : Tendsto (fun k ↦ scaledRatio' (seq k).1.1.1) atTop (𝓝 0) := by
      rw [tendsto_subtype_rng, Icc.coe_zero]; by_contra hnot
      rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hex⟩ := hnot
      obtain ⟨ns, hns, hge⟩ := exists_strictMono_mem_of_infinite'
        (S := {k | ε ≤ (scaledRatio' (seq k).1.1.1 : ℝ)}) (Set.infinite_iff_exists_gt.mpr fun N ↦
          let ⟨k, hk, hd⟩ := hex (N + 1)
          ⟨k, by rwa [Real.dist_0_eq_abs, abs_of_nonneg (scaledRatio' _).2.1] at hd, hk⟩)
      have hcyl : ∀ j, ∃ (l : L) (s : Set.Ioc (0 : ℝ) 1) (hs : s.1 ≤ (h l : ℝ)),
          (seq (ns j)).1.1.1 = mkCyl s hs := fun j ↦ scaledRelCyl_notMem_range_mkBase'
        fun ⟨_, hn'⟩ ↦ by have hgj : ε ≤ (scaledRatio' _ : ℝ) := hge j
                          rw [← hn', scaledRatio'_mkBase, Icc.coe_zero] at hgj; linarith
      choose l s hs hseq_eq using hcyl
      have hpair := (isEmbedding_toCylinder.tendsto_nhds_iff.mp hw).comp hns.tendsto_atTop
      rw [Function.comp_def, toCylinder_mkBase, MetrizableCylinder.tendsto_mkBase_iff_seq] at hpair
      have hs_lim : Tendsto (fun j ↦ (s j).1) atTop (𝓝 (0 : ℝ)) :=
        hpair.1.congr fun j ↦ by simp [hseq_eq j]
      have hfl_lim : Tendsto (fun j ↦ f (l j)) atTop (𝓝 n) :=
        hpair.2.congr fun j ↦ by simp [hseq_eq j]
      have hh_lim : Tendsto (fun j ↦ h (l j)) atTop (𝓝 0) := tendsto_subtype_rng.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hs_lim.div_const ε) (fun j ↦ (h (l j)).2.1) fun j ↦ by
        have hj : ε ≤ (scaledRatio' (seq (ns j)).1.1.1 : ℝ) := hge j
        rw [hseq_eq j, scaledRatio'_mkCyl,
          le_div_iff₀ (lt_of_lt_of_le (mem_Ioc.mp (s j).2).1 (hs j))] at hj
        exact (le_div_iff₀ hε).mpr (by linarith)
      obtain ⟨a, _, ms, hms, hla⟩ := (isCoerciveScale_iff.mp hh).2 l n hh_lim hfl_lim
      exact hn ((tendsto_nhds_unique (f.continuous.continuousAt.tendsto.comp hla)
        (hfl_lim.comp hms.tendsto_atTop)) ▸ (show a ∈ f ⁻¹' X by rwa [hpre]))
    have hdeform := (continuous_snd.comp continuous_cubeProjTriplet).continuousAt.tendsto.comp
      (hα0.prodMk_nhds (hs.prodMk_nhds hv))
    exact hdeform.congr fun k ↦ (cubeRelCylRaw_snd _ _ _).symm
  | cyl l r₀ hr₀ =>
    rw [cubeRelCylRaw_mkCyl]
    have hw' := isEmbedding_toCylinder.tendsto_nhds_iff.mp hw; rw [toCylinder_mkCyl] at hw'
    have ⟨hht, hleft⟩ :
        Tendsto (fun k ↦ ((seq k).1.1.1.toCylinder.height : ℝ)) atTop (𝓝 r₀.1) ∧
        Tendsto (fun k ↦ (seq k).1.1.1.toCylinder.toJoin.leftProj l) atTop (𝓝 l) :=
      (eq_or_lt_of_le (mem_Ioc.mp r₀.2).2).elim
        (fun h1 ↦ by rw [MetrizableCylinder.mkCyl_of_eq_one l h1] at hw'; rw [h1]
                     exact MetrizableCylinder.tendsto_mkTop_iff_seq.mp hw')
        fun h1 ↦ (MetrizableCylinder.tendsto_mkCyl_iff_seq h1).mp hw'
    have hev : ∀ᶠ k in atTop, ∃ (m' : L) (sk : Set.Ioc (0 : ℝ) 1) (hsk : sk.1 ≤ (h m' : ℝ)),
        (seq k).1.1.1 = mkCyl sk hsk :=
      (hht.eventually (Ioi_mem_nhds (mem_Ioc.mp r₀.2).1)).mono fun k hk ↦
        scaledRelCyl_notMem_range_mkBase' fun ⟨_, hn'⟩ ↦ by
          rw [← hn', toCylinder_mkBase, MetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
          linarith
    have hα_lim : Tendsto (fun k ↦ scaledRatio' (seq k).1.1.1) atTop
        (𝓝 (scaledRatio' (mkCyl (f := f) (h := h) r₀ hr₀))) := by
      rw [tendsto_subtype_rng, scaledRatio'_mkCyl]
      exact (hht.div ((continuous_subtype_val.comp h.continuous).continuousAt.tendsto.comp hleft)
        (lt_of_lt_of_le (mem_Ioc.mp r₀.2).1 hr₀).ne').congr'
        (hev.mono fun k ⟨m', sk, hsk, hseq_eq⟩ ↦ by simp [hseq_eq, scaledRatio'_mkCyl])
    have hq_lim := continuous_cubeProjTriplet.continuousAt.tendsto.comp
      (hα_lim.prodMk_nhds (hs.prodMk_nhds hv))
    exact (((continuous_mkPair (f := f) (h := h)).continuousAt.tendsto.comp
      (hleft.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hq_lim))).prodMk_nhds
      (continuous_snd.continuousAt.tendsto.comp hq_lim)).congr'
      (hev.mono fun k ⟨m', sk, hsk, hseq_eq⟩ ↦ by simp [hseq_eq, cubeRelCylRaw_mkCyl])

private lemma retractCubeRelCyl (f : C(L, M)) {A : Set L} {X : Set M}
    (hpre : f ⁻¹' X = A) {h : C(L, unitInterval)} (hh : IsCoerciveScale f A h) :
    let R := ScaledRelativeCylinder f h
    let X_R : Set R := mkBase '' X
    let L_R : Set R := Set.range (inclDom f h)
    ∃ ρ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval × unitInterval),
      (∀ q, (ρ q).1.1 ∈ L_R ∨ (ρ q).2.1 = 0 ∨ (ρ q).2.1 = 1 ∨ (ρ q).2.2 = 0) ∧
      (∀ (z : ↥(X_Rᶜ)) (s v : unitInterval),
        ((z : R) ∈ L_R ∨ s = 0 ∨ s = 1 ∨ v = 0) → ρ ((z, s), v) = (z, s, v)) ∧
      (∀ (w : ℕ → ↥(X_Rᶜ)) (s v : ℕ → unitInterval) (x₀ : R), x₀ ∈ X_R →
        Tendsto (fun k ↦ (w k : R)) atTop (𝓝 x₀) →
        ∃ y₀ ∈ X_R, ∃ s₀ v₀ : unitInterval, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          Tendsto (fun k ↦ ((ρ ((w (ns k), s (ns k)), v (ns k))).1 : R)) atTop (𝓝 y₀) ∧
          Tendsto (fun k ↦ (ρ ((w (ns k), s (ns k)), v (ns k))).2) atTop (𝓝 (s₀, v₀))) := by
  intro R X_R L_R; have hcont := continuous_cubeRelCylRaw f hpre hh
  let ρ : C((↥(X_Rᶜ) × unitInterval) × unitInterval, ↥(X_Rᶜ) × unitInterval × unitInterval) :=
    ⟨fun q ↦ (⟨(cubeRelCylRaw q.1.1.1 q.1.2 q.2).1,
        cubeRelCylRaw_mem_compl X q.1.1.2 q.1.2 q.2⟩, (cubeRelCylRaw q.1.1.1 q.1.2 q.2).2),
      ((continuous_fst.comp hcont).subtype_mk _).prodMk (continuous_snd.comp hcont)⟩
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro ⟨⟨w₀, s⟩, v⟩
    obtain ⟨z₀, hz₀⟩ := w₀
    revert hz₀
    induction z₀ using ScaledRelativeCylinder.ind with
    | base n =>
      intro hn
      rcases cubeProjTriplet_mem (r := scaledRatio' (mkBase (f := f) (h := h) n)) (s := s)
          (v := v) with h1 | h2
      · rw [scaledRatio'_mkBase] at h1
        exact False.elim ((cubeProjMu_pos 0 s v).ne' <| by
          have h1' := congrArg Subtype.val h1
          dsimp [cubeProjTriplet] at h1'
          simp at h1')
      · right; simpa [ρ, cubeRelCylRaw_mkBase, scaledRatio'_mkBase] using h2
    | cyl l r₀ hr₀ =>
      intro hc
      rcases cubeProjTriplet_mem (r := scaledRatio' (mkCyl (f := f) (h := h) r₀ hr₀)) (s := s)
          (v := v) with h1 | h2
      · left; refine ⟨l, ScaledRelativeCylinder.ext ?_⟩
        dsimp [ρ]; rw [cubeRelCylRaw_mkCyl]
        rw [toCylinder_mkPair, toCylinder_inclDom, h1, one_mul]
      · right; simpa [ρ, cubeRelCylRaw_mkCyl] using h2
  · rintro ⟨z, hz⟩ s v hp
    have hq : cubeProjTriplet (scaledRatio' z) s v = (scaledRatio' z, s, v) := by
      refine cubeProjTriplet_eq_self ?_
      rcases hp with ⟨l, hl⟩ | h0 | h1 | hv0
      · left; have hl' : inclDom f h l = z := hl
        have hlA : l ∉ A := fun hx ↦ hz <| by
          rw [← hl', inclDom_of_mem hh hx]; exact ⟨f l, by rwa [← mem_preimage, hpre], rfl⟩
        apply Subtype.ext
        rw [hl'.symm.trans (inclDom_of_notMem hh hlA), scaledRatio'_mkCyl]
        exact div_self ((hh.pos_iff l).mpr hlA).ne'
      · right; left; exact h0
      · right; right; left; exact h1
      · right; right; right; exact hv0
    have hfst : (cubeRelCylRaw z s v).1 = z := by
      revert hp
      induction z using ind with
      | base n => intro _; rw [cubeRelCylRaw_mkBase]
      | cyl l r₀ hr₀ =>
        intro _; rw [cubeRelCylRaw_mkCyl]; dsimp only
        rw [congrArg Prod.fst hq, scaledRelCyl_mkPair_scaledRatio']
    exact Prod.ext (Subtype.ext hfst) (by
      change (cubeProjTriplet (scaledRatio' z) s v).2 = (s, v); rw [hq])
  · intro w s v x₀ hx₀ hw
    obtain ⟨x, hxX, rfl⟩ := hx₀
    obtain ⟨sv₀, ns, hns, hsv₀⟩ := CompactSpace.tendsto_subseq fun k ↦ (ρ ((w k, s k), v k)).2
    exact ⟨_, ⟨x, hxX, rfl⟩, sv₀.1, sv₀.2, ns, hns,
      (tendsto_cubeRelCylRaw_fst_mkBase s v hw).comp hns.tendsto_atTop, hsv₀⟩
end

end RelCylCubeRetract

section LoopCancel
open unitInterval

private noncomputable def unitClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma continuous_unitClamp : Continuous unitClamp :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma unitClamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (unitClamp x : ℝ) = x := by
  dsimp [unitClamp]; rw [min_eq_left h1, max_eq_right h0]

private lemma unitClamp_eq_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    unitClamp x = ⟨x, h0, h1⟩ := Subtype.ext (unitClamp_of_mem h0 h1)

private lemma unitClamp_eq_zero {x : ℝ} (hx : x ≤ 0) : unitClamp x = 0 :=
  Subtype.ext (by dsimp [unitClamp]; rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx])

private lemma unitClamp_eq_one {x : ℝ} (hx : 1 ≤ x) : unitClamp x = 1 :=
  Subtype.ext (by dsimp [unitClamp]; rw [min_eq_right hx, max_eq_right zero_le_one])

private noncomputable def loopCancelG0 (sr : ℝ) : ℝ × ℝ :=
  let τr := (4 * sr - 1) / 3
  (if τr ≤ 1 / 3 then 0 else if τr ≤ 2 / 3 then 3 * τr - 1 else 1,
   if τr ≤ 1 / 3 then 3 * τr else if τr ≤ 2 / 3 then 1 else 3 - 3 * τr)

private lemma continuous_loopCancelG0 : Continuous loopCancelG0 := by
  have hτ : Continuous fun sr : ℝ ↦ (4 * sr - 1) / 3 := by fun_prop
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.if_le continuous_const
      (Continuous.if_le (by fun_prop) continuous_const hτ continuous_const fun x hx ↦ by
        linarith)
      hτ continuous_const fun x hx ↦ by
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith : (4 * x - 1) / 3 ≤ 2 / 3) hn]
        linarith
  · refine Continuous.if_le (by fun_prop)
      (Continuous.if_le continuous_const (by fun_prop) hτ continuous_const fun x hx ↦ by
        linarith)
      hτ continuous_const fun x hx ↦ by
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith : (4 * x - 1) / 3 ≤ 2 / 3) hn]
        linarith

private noncomputable def lcS1 {α : Type*} (Ω' : α × unitInterval → α) (r : α → α)
    (a : α) (sr vr : ℝ) : α :=
  let t := (sr - 2 * min vr (1 / 4)) / (1 - 2 * min vr (1 / 4))
  if t ≤ 1 / 2 then r (Ω' (a, unitClamp (2 * t))) else Ω' (a, unitClamp (2 - 2 * t))

private noncomputable def lcS2 {α : Type*} (Ω' : α × unitInterval → α) (r : α → α)
    (a : α) (sr vr : ℝ) : α :=
  if sr ≤ 1 / 2 then Ω' (a, unitClamp (1 - (4 * vr - 1) * min (4 * sr) (2 - 4 * sr)))
  else if sr ≤ 3 / 4 then r (Ω' (a, unitClamp (4 * sr - 2)))
  else Ω' (a, unitClamp (4 - 4 * sr))

private noncomputable def lcS3 {α : Type*} (Ω' : α × unitInterval → α)
    (a : α) (sr vr : ℝ) : α :=
  if sr ≤ 1 / 4 then Ω' (a, unitClamp (1 - 4 * sr))
  else
    let g0 := loopCancelG0 sr
    let w := 4 * vr - 2
    Ω' (Ω' (a, unitClamp ((1 - w) * g0.1 + w * ((4 * sr - 1) / 3))), unitClamp ((1 - w) * g0.2))

private noncomputable def lcS4 {α : Type*} (Ω' : α × unitInterval → α)
    (a : α) (sr vr : ℝ) : α :=
  let u := 4 - 4 * vr
  let gs := if sr ≤ 1 / 4 then 1 - 4 * sr else (4 * sr - 1) / 3
  Ω' (a, unitClamp (1 - u * (1 - gs)))

private noncomputable def loopCancelRev {α : Type*} (Ω' : α × unitInterval → α)
    (r : α → α) (a : α) (s v : unitInterval) : α :=
  if (v : ℝ) ≤ 1 / 4 then lcS1 Ω' r a s v
  else if (v : ℝ) ≤ 1 / 2 then lcS2 Ω' r a s v
  else if (v : ℝ) ≤ 3 / 4 then lcS3 Ω' a s v
  else lcS4 Ω' a s v

private noncomputable def loopCancelMap {α : Type*} (Ω' : α × unitInterval → α)
    (r : α → α) (a : α) (s v : unitInterval) : α :=
  loopCancelRev Ω' r a (σ s) v

private lemma exists_loopCancel_homotopy {α : Type*} [TopologicalSpace α] {S : Set α}
    (Ω' : C(α × unitInterval, α)) {r : C(α, α)} (hr : ∀ a, r a = Ω' (a, 1))
    (hloop0 : ∀ a, Ω' (a, 0) = a) (hr_idem : ∀ a, r (r a) = r a)
    (hS_fix : ∀ x ∈ S, r x = x) :
    let D' : C(α × unitInterval, α) :=
      twoPhaseHomotopy Ω' ⟨fun p ↦ r (Ω' (p.1, σ p.2)), by fun_prop⟩
        (fun a ↦ by change Ω' (a, 1) = r (Ω' (a, σ 0)); rw [symm_zero, ← hr, hr_idem])
    ∃ K : C((↥S × unitInterval) × unitInterval, α),
      (∀ x s, K ((x, s), 0) = D' (x.1, s)) ∧
      (∀ x s, K ((x, s), 1) = x.1) ∧
      (∀ x v, K ((x, 0), v) = x.1) ∧
      (∀ x v, K ((x, 1), v) = x.1) ∧
      (∀ x s v, (∃ t₁ t₂ : unitInterval, K ((x, s), v) = Ω' (Ω' (x.1, t₁), t₂)) ∨
        (∃ t : unitInterval, K ((x, s), v) = r (Ω' (x.1, t)))) := by
  intro D'
  have hR_zero (a : α) : Ω' (a, unitClamp 0) = a := by rw [unitClamp_eq_zero le_rfl, hloop0]
  have hR_one (a : α) : Ω' (a, unitClamp 1) = r a := by rw [unitClamp_eq_one le_rfl, ← hr]
  have hx_cont : Continuous fun q : (↥S × unitInterval) × unitInterval ↦ q.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hs_cont : Continuous fun q : (↥S × unitInterval) × unitInterval ↦ (q.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hv_cont : Continuous fun q : (↥S × unitInterval) × unitInterval ↦ (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hτ : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      ((q.1.2 : ℝ) - 2 * min (q.2 : ℝ) (1 / 4)) / (1 - 2 * min (q.2 : ℝ) (1 / 4)) :=
    (hs_cont.sub (continuous_const.mul (hv_cont.min continuous_const))).div
      (continuous_const.sub (continuous_const.mul (hv_cont.min continuous_const)))
      fun q ↦ by linarith [min_le_right (q.2 : ℝ) (1 / 4)]
  have h1 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      lcS1 Ω' r q.1.1.1 q.1.2 q.2 :=
    Continuous.if_le
      (r.continuous.comp (Ω'.continuous.comp (hx_cont.prodMk
        (continuous_unitClamp.comp (continuous_const.mul hτ)))))
      (Ω'.continuous.comp (hx_cont.prodMk
        (continuous_unitClamp.comp (continuous_const.sub (continuous_const.mul hτ)))))
      hτ continuous_const fun q hq ↦ by
        have h12 : 2 * (((q.1.2 : ℝ) - 2 * min (q.2 : ℝ) (1 / 4)) /
            (1 - 2 * min (q.2 : ℝ) (1 / 4))) = 1 := by rw [hq]; norm_num
        rw [h12, show (2 : ℝ) - 1 = 1 by norm_num, hR_one, hr_idem]
  have h2 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      lcS2 Ω' r q.1.1.1 q.1.2 q.2 :=
    Continuous.if_le
      (Ω'.continuous.comp (hx_cont.prodMk (continuous_unitClamp.comp (continuous_const.sub
        (((continuous_const.mul hv_cont).sub continuous_const).mul
          ((continuous_const.mul hs_cont).min
            (continuous_const.sub (continuous_const.mul hs_cont))))))))
      (Continuous.if_le
        (r.continuous.comp (Ω'.continuous.comp (hx_cont.prodMk
          (continuous_unitClamp.comp ((continuous_const.mul hs_cont).sub continuous_const)))))
        (Ω'.continuous.comp (hx_cont.prodMk
          (continuous_unitClamp.comp (continuous_const.sub (continuous_const.mul hs_cont)))))
        hs_cont continuous_const fun q hq ↦ by
          rw [hq]; norm_num; rw [hR_one, hr_idem])
      hs_cont continuous_const fun q hq ↦ by
        split_ifs with hle
        · rw [hq]; norm_num; rw [hR_one, hR_zero, hS_fix _ q.1.1.2]
        · exact absurd (by linarith : (q.1.2 : ℝ) ≤ 3 / 4) hle
  have h3 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      lcS3 Ω' q.1.1.1 q.1.2 q.2 := by
    have hg0 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
        loopCancelG0 (q.1.2 : ℝ) := continuous_loopCancelG0.comp hs_cont
    refine Continuous.if_le
      (Ω'.continuous.comp (hx_cont.prodMk
        (continuous_unitClamp.comp (continuous_const.sub (continuous_const.mul hs_cont)))))
      (Ω'.continuous.comp ((Ω'.continuous.comp (hx_cont.prodMk (continuous_unitClamp.comp
        (((continuous_const.sub ((continuous_const.mul hv_cont).sub continuous_const)).mul
          (continuous_fst.comp hg0)).add (((continuous_const.mul hv_cont).sub
          continuous_const).mul (((continuous_const.mul hs_cont).sub continuous_const).div_const
          3)))))).prodMk (continuous_unitClamp.comp ((continuous_const.sub
            ((continuous_const.mul hv_cont).sub continuous_const)).mul
            (continuous_snd.comp hg0)))))
      hs_cont continuous_const fun q hq ↦ by
        have hg0_q : loopCancelG0 (q.1.2 : ℝ) = (0, 0) := by
          dsimp [loopCancelG0]; rw [hq]; norm_num
        rw [hg0_q, hq]; norm_num
        simp only [unitClamp_eq_zero le_rfl, hloop0]
  have hgs : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      if (q.1.2 : ℝ) ≤ 1 / 4 then 1 - 4 * (q.1.2 : ℝ) else (4 * (q.1.2 : ℝ) - 1) / 3 :=
    Continuous.if_le (continuous_const.sub (continuous_const.mul hs_cont))
      (((continuous_const.mul hs_cont).sub continuous_const).div_const 3) hs_cont continuous_const
      fun q hq ↦ by rw [hq]; norm_num
  have h4 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      lcS4 Ω' q.1.1.1 q.1.2 q.2 :=
    Ω'.continuous.comp (hx_cont.prodMk (continuous_unitClamp.comp (continuous_const.sub
      ((continuous_const.sub (continuous_const.mul hv_cont)).mul (continuous_const.sub hgs)))))
  have h34 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      if (q.2 : ℝ) ≤ 3 / 4 then lcS3 Ω' q.1.1.1 q.1.2 q.2 else lcS4 Ω' q.1.1.1 q.1.2 q.2 :=
    Continuous.if_le h3 h4 hv_cont continuous_const fun q hq ↦ by
      dsimp only [lcS3, lcS4] at hq ⊢; rw [hq]
      split_ifs with hs
      · exact congrArg (fun x ↦ Ω' (q.1.1.1, unitClamp x)) (by ring)
      · norm_num; simp only [unitClamp_eq_zero le_rfl, hloop0]
  have h234 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      if (q.2 : ℝ) ≤ 1 / 2 then lcS2 Ω' r q.1.1.1 q.1.2 q.2
      else if (q.2 : ℝ) ≤ 3 / 4 then lcS3 Ω' q.1.1.1 q.1.2 q.2
      else lcS4 Ω' q.1.1.1 q.1.2 q.2 :=
    Continuous.if_le h2 h34 hv_cont continuous_const fun q hq ↦ by
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith : (q.2 : ℝ) ≤ 3 / 4) hn]
      dsimp only [lcS2, lcS3, loopCancelG0] at hq ⊢; rw [hq]
      by_cases hs1 : (q.1.2 : ℝ) ≤ 1 / 4
      · have hs2 : (q.1.2 : ℝ) ≤ 1 / 2 := by linarith
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hs1 hn, min_eq_left (by linarith)]
        exact congrArg (fun x ↦ Ω' (q.1.1.1, unitClamp x)) (by ring)
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hs1]
        by_cases hs2 : (q.1.2 : ℝ) ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs2 hn, min_eq_right (by linarith),
            ite_eq_left_iff.mpr fun hn ↦
              absurd (by linarith : (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 1 / 3) hn,
            ite_eq_left_iff.mpr fun hn ↦
              absurd (by linarith : (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 1 / 3) hn]
          norm_num; rw [hR_zero]
          exact congrArg (fun x ↦ Ω' (q.1.1.1, unitClamp x)) (by ring)
        · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hs2,
            ite_eq_right_iff.mpr fun hn ↦
              absurd (by linarith : ¬ (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 1 / 3) (fun h ↦ h hn)]
          by_cases hs3 : (q.1.2 : ℝ) ≤ 3 / 4
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs3 hn,
              ite_eq_right_iff.mpr fun hn ↦
                absurd (by linarith : ¬ (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 1 / 3) (fun h ↦ h hn),
              ite_eq_left_iff.mpr fun hn ↦
                absurd (by linarith : (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 2 / 3) hn,
              ite_eq_left_iff.mpr fun hn ↦
                absurd (by linarith : (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 2 / 3) hn]
            norm_num; rw [hR_one]
            exact congrArg (fun x ↦ r (Ω' (q.1.1.1, unitClamp x))) (by ring)
          · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hs3,
              ite_eq_right_iff.mpr fun hn ↦
                absurd (by linarith : ¬ (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 1 / 3) (fun h ↦ h hn),
              ite_eq_right_iff.mpr fun hn ↦
                absurd (by linarith : ¬ (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 2 / 3) (fun h ↦ h hn),
              ite_eq_right_iff.mpr fun hn ↦
                absurd (by linarith : ¬ (4 * (q.1.2 : ℝ) - 1) / 3 ≤ 2 / 3) (fun h ↦ h hn)]
            norm_num; rw [hR_one, hS_fix _ q.1.1.2]
            exact congrArg (fun x ↦ Ω' (q.1.1.1, unitClamp x)) (by ring)
  have h1234 : Continuous fun q : (↥S × unitInterval) × unitInterval ↦
      loopCancelRev Ω' r q.1.1.1 q.1.2 q.2 :=
    Continuous.if_le h1 h234 hv_cont continuous_const fun q hq ↦ by
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith : (q.2 : ℝ) ≤ 1 / 2) hn]
      dsimp only [lcS1, lcS2] at hq ⊢; rw [hq, min_eq_left (by norm_num)]
      have hd : (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
      by_cases hs2 : (q.1.2 : ℝ) ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs2 hn,
          ite_eq_left_iff.mpr fun hn ↦
            absurd (by rw [hd]; linarith : ((q.1.2 : ℝ) - 2 * (1 / 4 : ℝ)) /
              (1 - 2 * (1 / 4 : ℝ)) ≤ 1 / 2) hn]
        have hx1 : 2 * (((q.1.2 : ℝ) - 2 * (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ))) ≤ 0 := by
          rw [hd]; linarith
        have hx2 : 1 - (4 * (1 / 4 : ℝ) - 1) * min (4 * (q.1.2 : ℝ)) (2 - 4 * (q.1.2 : ℝ)) =
            1 := by ring
        rw [unitClamp_eq_zero hx1, hloop0, hx2, hR_one, hS_fix _ q.1.1.2]
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hs2]
        by_cases hs3 : (q.1.2 : ℝ) ≤ 3 / 4
        · have htle : ((q.1.2 : ℝ) - 2 * (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ)) ≤ 1 / 2 := by
            rw [hd]; linarith
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd htle hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd hs3 hn]
          exact congrArg (fun x ↦ r (Ω' (q.1.1.1, unitClamp x))) (by ring)
        · have htgt : ¬ ((q.1.2 : ℝ) - 2 * (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ)) ≤ 1 / 2 := by
            rw [hd]; linarith
          rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn htgt,
            ite_eq_right_iff.mpr fun hn ↦ absurd hn hs3]
          exact congrArg (fun x ↦ Ω' (q.1.1.1, unitClamp x)) (by ring)
  let K : C((↥S × unitInterval) × unitInterval, α) :=
    ⟨fun q ↦ loopCancelMap Ω' r q.1.1.1 q.1.2 q.2,
      h1234.comp (((continuous_fst.comp continuous_fst).prodMk
        (continuous_symm.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)⟩
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s
    change loopCancelRev Ω' r x.1 (σ s) 0 = D' (x.1, s)
    dsimp only [loopCancelRev, lcS1]
    rw [Icc.coe_zero, ite_eq_left_iff.mpr fun h : ¬ (0 : ℝ) ≤ 1 / 4 ↦ absurd (by norm_num) h]
    split_ifs with ht
    · have ht0 : ((σ s : ℝ) - 2 * min (0 : ℝ) (1 / 4)) /
          (1 - 2 * min (0 : ℝ) (1 / 4)) = 1 - (s : ℝ) := by
        simp [unitInterval.symm]
      rw [ht0]
      have hsge : 1 / 2 ≤ (s : ℝ) := by rw [ht0] at ht; linarith
      rw [twoPhaseHomotopy_of_ge _ _ _ x.1 hsge]
      dsimp only [ContinuousMap.coe_mk]
      have hσ : σ (⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ : unitInterval) =
          unitClamp (2 * (1 - (s : ℝ))) := by
        rw [unitClamp_eq_of_mem (by linarith [s.2.2]) (by linarith)]
        exact Subtype.ext (by simp [unitInterval.symm]; ring)
      rw [hσ]
    · have ht0 : ((σ s : ℝ) - 2 * min (0 : ℝ) (1 / 4)) /
          (1 - 2 * min (0 : ℝ) (1 / 4)) = 1 - (s : ℝ) := by
        simp [unitInterval.symm]
      rw [ht0]
      have hsle : (s : ℝ) ≤ 1 / 2 := by rw [ht0] at ht; linarith
      rw [twoPhaseHomotopy_of_le _ _ _ x.1 hsle]
      have harg : 2 - 2 * (1 - (s : ℝ)) = 2 * (s : ℝ) := by ring
      rw [harg, unitClamp_eq_of_mem (by linarith [s.2.1]) (by linarith)]
  · intro x s
    change loopCancelRev Ω' r x.1 (σ s) 1 = x.1
    dsimp only [loopCancelRev, lcS4]
    rw [Icc.coe_one]
    have hn1 : ¬ (1 : ℝ) ≤ 1 / 4 := by norm_num
    have hn2 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have hn3 : ¬ (1 : ℝ) ≤ 3 / 4 := by norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn3)]
    have hzero : 1 - (4 - 4 * (1 : ℝ)) *
        (1 - if (σ s : ℝ) ≤ 1 / 4 then 1 - 4 * (σ s : ℝ) else (4 * (σ s : ℝ) - 1) / 3) = 1 := by
      ring
    rw [hzero, hR_one, hS_fix _ x.2]
  · intro x v
    change loopCancelRev Ω' r x.1 (σ (0 : unitInterval)) v = x.1
    dsimp only [loopCancelRev, lcS1, lcS2, lcS3, lcS4]
    rw [symm_zero, Icc.coe_one]
    by_cases hv1 : (v : ℝ) ≤ 1 / 4
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv1 hn, min_eq_left hv1]
      have hdiv : ((1 : ℝ) - 2 * (v : ℝ)) / (1 - 2 * (v : ℝ)) = 1 := div_self (by linarith)
      rw [hdiv, ite_eq_right_iff.mpr fun h : (1 : ℝ) ≤ 1 / 2 ↦ absurd h (by norm_num)]
      norm_num; rw [unitClamp_eq_zero le_rfl, hloop0]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv1]
      by_cases hv2 : (v : ℝ) ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv2 hn,
          ite_eq_right_iff.mpr fun h : (1 : ℝ) ≤ 1 / 2 ↦ absurd h (by norm_num),
          ite_eq_right_iff.mpr fun h : (1 : ℝ) ≤ 3 / 4 ↦ absurd h (by norm_num)]
        norm_num; rw [unitClamp_eq_zero le_rfl, hloop0]
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv2]
        by_cases hv3 : (v : ℝ) ≤ 3 / 4
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv3 hn,
            ite_eq_right_iff.mpr fun h : (1 : ℝ) ≤ 1 / 4 ↦ absurd h (by norm_num)]
          have hg0 : loopCancelG0 1 = (1, 0) := by dsimp [loopCancelG0]; norm_num
          rw [hg0]; norm_num
          rw [unitClamp_eq_zero le_rfl, unitClamp_eq_one (by norm_num), hloop0, ← hr, hS_fix _ x.2]
        · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv3,
            ite_eq_right_iff.mpr fun h : (1 : ℝ) ≤ 1 / 4 ↦ absurd h (by norm_num)]
          have h1 : 1 - (4 - 4 * (v : ℝ)) * (1 - (4 * (1 : ℝ) - 1) / 3) = 1 := by ring
          rw [h1, hR_one, hS_fix _ x.2]
  · intro x v
    change loopCancelRev Ω' r x.1 (σ (1 : unitInterval)) v = x.1
    dsimp only [loopCancelRev, lcS1, lcS2, lcS3, lcS4]
    rw [symm_one, Icc.coe_zero]
    by_cases hv1 : (v : ℝ) ≤ 1 / 4
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv1 hn, min_eq_left hv1]
      have hle : ((0 : ℝ) - 2 * (v : ℝ)) / (1 - 2 * (v : ℝ)) ≤ 1 / 2 :=
        (div_nonpos_of_nonpos_of_nonneg (by linarith [v.2.1]) (by linarith)).trans (by norm_num)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]
      rw [unitClamp_eq_zero (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [v.2.1]) (by linarith))), hloop0,
        hS_fix _ x.2]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv1]
      by_cases hv2 : (v : ℝ) ≤ 1 / 2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) hn]
        norm_num; rw [hR_one, hS_fix _ x.2]
      · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv2]
        by_cases hv3 : (v : ℝ) ≤ 3 / 4
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hv3 hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 4) hn]
          norm_num; rw [hR_one, hS_fix _ x.2]
        · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hv3,
            ite_eq_left_iff.mpr fun hn ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 4) hn]
          norm_num; rw [hR_one, hS_fix _ x.2]
  · intro x s v
    change (∃ t₁ t₂ : unitInterval, loopCancelRev Ω' r x.1 (σ s) v = Ω' (Ω' (x.1, t₁), t₂)) ∨
      (∃ t : unitInterval, loopCancelRev Ω' r x.1 (σ s) v = r (Ω' (x.1, t)))
    dsimp only [loopCancelRev, lcS1, lcS2, lcS3, lcS4]
    split_ifs <;>
      first
      | exact Or.inr ⟨_, rfl⟩
      | exact Or.inl ⟨_, 0, by rw [hloop0]⟩
      | exact Or.inl ⟨_, _, rfl⟩

end LoopCancel

end Helpers

section Theorem313

/-- **Theorem 3.15** (`WC_is_fdr`, `fSh_frac.tex:1275-1278, 1310-1371`): a continuous map
`i : C(A, X)` between metrizable spaces is an FDR-embedding if and only if it is a closed
embedding and a fine shape equivalence. -/
theorem isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv {A X : Type u}
    [TopologicalSpace A] [TopologicalSpace X] [MetrizableSpace A] [MetrizableSpace X]
    (i : C(A, X)) :
    IsFdrEmbedding i ↔ Topology.IsClosedEmbedding i ∧ IsFineShapeEquiv i := by
  refine ⟨fun hi ↦ ⟨hi.isClosedEmbedding, hi.isFineShapeEquiv⟩, fun ⟨hi_ce, hi_fsh⟩ ↦ ?_⟩
  obtain ⟨E_A⟩ := AmbientArEmbedding.exists A
  obtain ⟨E_X⟩ := AmbientArEmbedding.exists X
  obtain ⟨iBar, hiBar_eq, hiBar_pre⟩ := extend_map_to_approaching_emb
    E_A.isClosedEmbedding_incl E_X.isClosedEmbedding_incl E_X.isAr E_X.negligible i
  let L := E_A.ambient
  let A_L : Set L := Set.range E_A.incl
  let X_E : Set E_X.ambient := Set.range E_X.incl
  have hA_L_cl : IsClosed A_L := E_A.isClosedEmbedding_incl.isClosed_range
  have hiBar_dom_eq : A_L.domRestrict iBar =
      E_X.incl ∘ i ∘ E_A.isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm := by
    ext ⟨z, hz⟩
    obtain ⟨a, ha⟩ := hz
    have h1 : (E_A.isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm ⟨z, ⟨a, ha⟩⟩) = a := by
      apply E_A.isClosedEmbedding_incl.injective
      have := congrArg Subtype.val
        (E_A.isClosedEmbedding_incl.isEmbedding.toHomeomorph.apply_symm_apply ⟨z, ⟨a, ha⟩⟩)
      exact this.trans ha.symm
    simp only [domRestrict_apply, Function.comp_apply]
    rw [h1, ← ha, hiBar_eq]
  have hiBar_prop : IsProperMap (A_L.domRestrict iBar) := by
    rw [hiBar_dom_eq]
    exact (E_X.isClosedEmbedding_incl.comp (hi_ce.comp
      E_A.isClosedEmbedding_incl.isEmbedding.toHomeomorph.symm.isClosedEmbedding)).isProperMap
  have hiBar_inj : Set.InjOn iBar A_L := fun z₁ hz₁ z₂ hz₂ hxy ↦ by
    obtain ⟨a₁, rfl⟩ := hz₁; obtain ⟨a₂, rfl⟩ := hz₂
    rw [hiBar_eq, hiBar_eq] at hxy
    exact congrArg E_A.incl (hi_ce.injective (E_X.isClosedEmbedding_incl.injective hxy))
  let hScale := canonicalScale iBar hA_L_cl hiBar_prop
  have hh := isCoerciveScale_canonicalScale iBar hA_L_cl hiBar_prop
  let M := ScaledRelativeCylinder iBar hScale
  have hM_ar : IsAbsoluteRetractForMetrizable M :=
    (RelativeMetrizableCylinder.isAbsoluteRetractForMetrizable E_A.isAr E_X.isAr iBar hA_L_cl
      hiBar_prop).of_homeomorph (RelativeMetrizableCylinder.homeomorphScaled hh)
  let : MetrizableSpace M := hM_ar.metrizableSpace
  let mkBaseC : C(E_X.ambient, M) :=
    ⟨ScaledRelativeCylinder.mkBase, ScaledRelativeCylinder.isClosedEmbedding_mkBase.continuous⟩
  let inclX : C(X, M) := mkBaseC.comp E_X.incl
  have hiX_ce : Topology.IsClosedEmbedding inclX :=
    (ScaledRelativeCylinder.isClosedEmbedding_mkBase (f := iBar) (h := hScale)).comp
      E_X.isClosedEmbedding_incl
  let X_M : Set M := Set.range inclX
  have hX_M_eq : X_M = ScaledRelativeCylinder.mkBase (f := iBar) (h := hScale) '' X_E := by
    ext m; simp [X_M, X_E, inclX, mkBaseC]
  have hX_M_neg : IsDeformationNegligible X_M := by
    rw [hX_M_eq]
    exact ScaledRelativeCylinder.isDeformationNegligible_image_mkBase E_X.negligible hiBar_pre
      hh.eq_zero_iff
  let inclL : C(L, M) := ScaledRelativeCylinder.inclDom iBar hScale
  have hiL_ce : Topology.IsClosedEmbedding inclL :=
    ScaledRelativeCylinder.isClosedEmbedding_inclDom hh hiBar_inj
  let L_M : Set M := Set.range inclL
  have hinter : L_M ∩ X_M = Set.range (inclX.comp i) := by
    rw [hX_M_eq, ScaledRelativeCylinder.range_inclDom_inter_image_mkBase_eq_image hh hiBar_pre]
    ext m; simp only [mem_image, mem_range, ContinuousMap.comp_apply, inclX, mkBaseC]
    constructor
    · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
      rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq]
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨E_A.incl a, mem_range_self a, ?_⟩
      change ScaledRelativeCylinder.inclDom iBar hScale (E_A.incl a) =
        ScaledRelativeCylinder.mkBase (E_X.incl (i a))
      rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq]
  let eL : L ≃ₜ ↥L_M := hiL_ce.isEmbedding.toHomeomorph
  have hL_M_ar : IsAbsoluteRetractForMetrizable ↥L_M := E_A.isAr.of_homeomorph eL
  have hnegA : IsDeformationNegligible (Subtype.val ⁻¹' Set.range (inclX.comp i) : Set ↥L_M) := by
    have himg : eL '' A_L = (Subtype.val ⁻¹' Set.range (inclX.comp i) : Set ↥L_M) := by
      ext ⟨z, hzL⟩; simp only [mem_image, mem_preimage, mem_range, ContinuousMap.comp_apply]
      constructor
      · rintro ⟨y, ⟨a, rfl⟩, hye⟩
        have heq : inclL (E_A.incl a) = z := congrArg Subtype.val hye
        rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq] at heq
        exact ⟨a, heq⟩
      · rintro ⟨a, ha⟩
        refine ⟨E_A.incl a, mem_range_self a, Subtype.ext ?_⟩
        change inclL (E_A.incl a) = z
        rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq]
        exact ha
    rw [← himg]; exact E_A.negligible.of_homeomorph eL
  let E_X' : AmbientArEmbedding X := ⟨M, hM_ar, inclX, hiX_ce, hX_M_neg⟩
  let inclA_L : C(A, ↥L_M) := ⟨fun a ↦ eL (E_A.incl a), eL.continuous.comp E_A.incl.continuous⟩
  have hiA_L_ce : Topology.IsClosedEmbedding inclA_L :=
    eL.isClosedEmbedding.comp E_A.isClosedEmbedding_incl
  have hrange_inclA_L : Set.range inclA_L =
      (Subtype.val ⁻¹' Set.range (inclX.comp i) : Set ↥L_M) := by
    ext ⟨z, hzL⟩; simp only [mem_range, mem_preimage, ContinuousMap.comp_apply, inclA_L]
    constructor
    · rintro ⟨a, ha⟩
      have heq : inclL (E_A.incl a) = z := congrArg Subtype.val ha
      rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq] at heq
      exact ⟨a, heq⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      change inclL (E_A.incl a) = z
      rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq]
      exact ha
  let E_A' : AmbientArEmbedding A :=
    ⟨↥L_M, hL_M_ar, inclA_L, hiA_L_ce, by rw [hrange_inclA_L]; exact hnegA⟩
  have hpre_val : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥L_M, M)) ⁻¹' Set.range E_X'.incl =
      Set.range E_A'.incl := by
    rw [hrange_inclA_L]; ext ⟨z, hzL⟩; simp only [mem_preimage]
    constructor
    · intro hzX; rw [← hinter]; exact ⟨hzL, hzX⟩
    · intro hzA; rw [← hinter] at hzA; exact hzA.2
  have hext_val : ∀ a : A, (⟨Subtype.val, continuous_subtype_val⟩ : C(↥L_M, M)) (E_A'.incl a) =
      E_X'.incl (i a) := fun a ↦ by
    change inclL (E_A.incl a) = inclX (i a)
    rw [ScaledRelativeCylinder.inclDom_of_mem hh (mem_range_self a), hiBar_eq]; rfl
  let iCompl : C(E_A'.compl, E_X'.compl) :=
    restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩ hpre_val
  have hiCompl_eq : inducedFineShape i = FineShapeHom.mk ⟨E_A', E_X', iCompl,
      isApproachingMap_restrictComplOfPreimage _ hpre_val⟩ :=
    inducedFineShape_eq_mk_of_extends i E_A' E_X' ⟨Subtype.val, continuous_subtype_val⟩
      hext_val hpre_val
  obtain ⟨g, hg_left, hg_right⟩ := (isFineShapeEquiv_iff i).mp hi_fsh
  obtain ⟨φ, hφ, hφ_eq⟩ := exists_rep_with_ambient g E_X' E_A'
  rw [hiCompl_eq, ← hφ_eq, FineShapeHom.comp_mk_same_mid, ← FineShapeHom.mk_id_compl E_A',
    FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff] at hg_left
  rw [hiCompl_eq, ← hφ_eq, FineShapeHom.comp_mk_same_mid, ← FineShapeHom.mk_id_compl E_X',
    FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff] at hg_right
  obtain ⟨H_Φ⟩ := (approachingHomotopic_iff _ _).mp hg_right.symm
  obtain ⟨H_Ψ⟩ := (approachingHomotopic_iff _ _).mp hg_left.symm
  let Φ : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)) := H_Φ.toProd
  let Ψ : C(E_A'.compl × unitInterval, E_A'.compl) := H_Ψ.toProd
  have hX_M_eq2 : ScaledRelativeCylinder.mkBase (f := iBar) (h := hScale) '' X_E = X_M :=
    hX_M_eq.symm
  obtain ⟨θ₀, hθ₀_zero, hθ₀_one, hθ₀_fix, hθ₀_appr⟩ :=
    exists_approachingSDR_relCyl_complProd_zero iBar hiBar_pre hh
  let eComplM : ↥((ScaledRelativeCylinder.mkBase (f := iBar) (h := hScale) '' X_E)ᶜ) ≃ₜ
      ↥(X_Mᶜ) := Homeomorph.setCongr (congrArg compl hX_M_eq2)
  let K₀ : Set (↥(X_Mᶜ) × unitInterval) := {p | (p.1 : M) ∈ L_M ∨ p.2 = 0}
  have hΦ₁ (m : ↥(X_Mᶜ)) : Φ (m, 1) = iCompl (φ m) := H_Φ.toProd_one m
  have hΨ₁ (l : E_A'.compl) : Ψ (l, 1) = φ (iCompl l) := H_Ψ.toProd_one l
  have hiCompl_coe (l : E_A'.compl) : (iCompl l : M) = l.1.1 :=
    restrictComplOfPreimage_apply_coe ⟨Subtype.val, continuous_subtype_val⟩ hpre_val l
  have hm_compl (p : ↥(X_Mᶜ) × unitInterval) (hp : p.2 ≠ 0) (hpK : p ∈ K₀) :
      p.1.1 ∈ L_M := hpK.resolve_right hp
  have hm_L (p : ↥(X_Mᶜ) × unitInterval) (hpL : (p.1 : M) ∈ L_M) :
      (⟨p.1.1, hpL⟩ : ↥L_M) ∈ (Set.range E_A'.incl)ᶜ := fun hA ↦
    p.1.2 (by rw [← hpre_val] at hA; exact hA)
  let ωFun : ↥K₀ → E_A'.compl := fun p ↦
    if hp0 : p.1.2 = 0 then φ p.1.1
    else Ψ (⟨⟨p.1.1.1, hm_compl p.1 hp0 p.2⟩, hm_L p.1 (hm_compl p.1 hp0 p.2)⟩, σ p.1.2)
  have hω_zero (p : ↥K₀) (hp0 : p.1.2 = 0) : ωFun p = φ p.1.1 := by
    dsimp [ωFun]; split_ifs; rfl
  have hω_L (p : ↥K₀) (hpL : (p.1.1 : M) ∈ L_M) :
      ωFun p = Ψ (⟨⟨p.1.1.1, hpL⟩, hm_L p.1 hpL⟩, σ p.1.2) := by
    dsimp [ωFun]; split_ifs with hp0
    · rw [hp0, symm_zero, hΨ₁]
      exact congrArg φ (Subtype.ext (hiCompl_coe ⟨⟨p.1.1.1, hpL⟩, hm_L p.1 hpL⟩).symm)
    · rfl
  have hKL_cl : IsClosed {p : ↥(X_Mᶜ) × unitInterval | (p.1 : M) ∈ L_M} :=
    (hiL_ce.isClosed_range.preimage continuous_subtype_val).preimage continuous_fst
  have hK0_cl : IsClosed {p : ↥(X_Mᶜ) × unitInterval | p.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  let B_L : Set ↥K₀ := {p | (p.1.1 : M) ∈ L_M}
  let B_0 : Set ↥K₀ := {p | p.1.2 = 0}
  have hB_L_cl : IsClosed B_L := hKL_cl.preimage continuous_subtype_val
  have hB_0_cl : IsClosed B_0 := hK0_cl.preimage continuous_subtype_val
  have hB_cov : B_L ∪ B_0 = Set.univ := Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ p.2⟩
  have hω_cont_L : ContinuousOn ωFun B_L := continuousOn_iff_continuous_domRestrict.mpr <|
    (Ψ.continuous.comp (((((continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk
      fun q : ↥B_L ↦ q.2).subtype_mk fun q : ↥B_L ↦ hm_L q.1.1 q.2).prodMk
      (continuous_symm.comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val)))))).congr fun q ↦ (hω_L q.1 q.2).symm
  have hω_cont_0 : ContinuousOn ωFun B_0 :=
    (φ.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hω_zero
  have hω_cont : Continuous ωFun := by
    rw [continuous_iff_isClosed]; intro F hF
    have heq : ωFun ⁻¹' F = (B_L ∩ ωFun ⁻¹' F) ∪ (B_0 ∩ ωFun ⁻¹' F) := by
      rw [← union_inter_distrib_right, hB_cov, univ_inter]
    exact heq ▸ (hω_cont_L.preimage_isClosed_of_isClosed hB_L_cl hF).union
      (hω_cont_0.preimage_isClosed_of_isClosed hB_0_cl hF)
  let ω : C(↥K₀, E_A'.compl) := ⟨ωFun, hω_cont⟩
  have hθ₀_K₀ (p : ↥(X_Mᶜ) × unitInterval) : θ₀ ((eComplM.symm p.1, p.2), 1) ∈
      {q : ↥((ScaledRelativeCylinder.mkBase (f := iBar) (h := hScale) '' X_E)ᶜ) × unitInterval |
        q.1.1 ∈ L_M ∨ q.2 = 0} := hθ₀_one _
  let θ₀Proj : ↥(X_Mᶜ) × unitInterval → ↥K₀ := fun p ↦
    ⟨(eComplM (θ₀ ((eComplM.symm p.1, p.2), 1)).1, (θ₀ ((eComplM.symm p.1, p.2), 1)).2),
      hθ₀_K₀ p⟩
  let Ω : C(↥(X_Mᶜ) × unitInterval, E_A'.compl) :=
    ω.comp ⟨θ₀Proj, ((eComplM.continuous.comp (continuous_fst.comp (θ₀.continuous.comp
      (((eComplM.symm.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
        continuous_const)))).prodMk (continuous_snd.comp (θ₀.continuous.comp
      (((eComplM.symm.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
        continuous_const)))).subtype_mk _⟩
  have hΩ_zero (m : ↥(X_Mᶜ)) : Ω (m, 0) = φ m := by
    have hfix : θ₀ ((eComplM.symm m, 0), 1) = (eComplM.symm m, 0) :=
      hθ₀_fix (eComplM.symm m, 0) 1 (Or.inr rfl)
    have hproj : θ₀Proj (m, 0) = ⟨(m, 0), Or.inr rfl⟩ := Subtype.ext <| Prod.ext
      (by dsimp [θ₀Proj]; rw [hfix]; simp) (by dsimp [θ₀Proj]; rw [hfix])
    change ω (θ₀Proj (m, 0)) = φ m
    rw [hproj]; exact hω_zero ⟨(m, 0), Or.inr rfl⟩ rfl
  have hΩ_L_one (l : ↥(X_Mᶜ)) (hl : (l : M) ∈ L_M) :
      Ω (l, 1) = ⟨⟨l.1, hl⟩, hm_L (l, 1) hl⟩ := by
    have hfix : θ₀ ((eComplM.symm l, 1), 1) = (eComplM.symm l, 1) :=
      hθ₀_fix (eComplM.symm l, 1) 1 (Or.inl hl)
    have hproj : θ₀Proj (l, 1) = ⟨(l, 1), Or.inl hl⟩ := Subtype.ext <| Prod.ext
      (by dsimp [θ₀Proj]; rw [hfix]; simp) (by dsimp [θ₀Proj]; rw [hfix])
    change ω (θ₀Proj (l, 1)) = ⟨⟨l.1, hl⟩, hm_L (l, 1) hl⟩
    rw [hproj]; change ωFun ⟨(l, 1), Or.inl hl⟩ = _
    rw [hω_L ⟨(l, 1), Or.inl hl⟩ hl]
    change Ψ (⟨⟨l.1, hl⟩, hm_L (l, 1) hl⟩, σ (1 : unitInterval)) = _
    rw [symm_one, H_Ψ.toProd_zero, ContinuousMap.id_apply]
  have hΩ_appr (m : ℕ → ↥(X_Mᶜ)) (t : ℕ → unitInterval) (x₀ : M) (hx₀ : x₀ ∈ X_M)
      (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x₀)) :
      ∃ y₀ ∈ X_M, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (iCompl (Ω (m (ns k), t (ns k))) : M)) atTop (𝓝 y₀) := by
    have hw_eq : Tendsto (fun k ↦ ((eComplM.symm (m k) : ↥((ScaledRelativeCylinder.mkBase
        (f := iBar) (h := hScale) '' X_E)ᶜ)) : M)) atTop (𝓝 x₀) := hm
    obtain ⟨y₁, hy₁, s₁, ns₁, hns₁, hy₁_lim, hs₁_lim⟩ :=
      hθ₀_appr (fun k ↦ eComplM.symm (m k)) t (fun _ ↦ 1) x₀ (hX_M_eq2 ▸ hx₀) hw_eq
    have hy₁M : y₁ ∈ X_M := hX_M_eq2.symm ▸ hy₁
    let q : ℕ → ↥K₀ := fun j ↦ θ₀Proj (m (ns₁ j), t (ns₁ j))
    by_cases hfreq : ∃ᶠ j in atTop, (q j).1.2 = 0
    · obtain ⟨ns₂, hns₂, hq0⟩ := extraction_of_frequently_atTop hfreq
      have hq_lim : Tendsto (fun k ↦ (q (ns₂ k)).1.1.1) atTop (𝓝 y₁) :=
        hy₁_lim.comp hns₂.tendsto_atTop
      obtain ⟨⟨a, haL⟩, ha_mem, ns₃, hns₃, ha_lim⟩ :=
        (isApproachingMap_iff _ _ _).mp hφ (fun k ↦ (q (ns₂ k)).1.1) y₁ hy₁M hq_lim
      have haM : a ∈ X_M := by
        rw [hrange_inclA_L] at ha_mem
        exact (hinter.symm ▸ ha_mem : a ∈ L_M ∩ X_M).2
      refine ⟨a, haM, ns₁ ∘ ns₂ ∘ ns₃, hns₁.comp (hns₂.comp hns₃),
        (tendsto_subtype_rng.mp ha_lim).congr fun k ↦ ?_⟩
      have hωq : ω (q (ns₂ (ns₃ k))) = φ (q (ns₂ (ns₃ k))).1.1 := hω_zero _ (hq0 (ns₃ k))
      change ((φ (q (ns₂ (ns₃ k))).1.1 : E_A'.compl) : M) = (iCompl (ω (q (ns₂ (ns₃ k)))) : M)
      rw [hωq, hiCompl_coe]
    · have hgt : ∀ᶠ j in atTop, (q j).1.2 ≠ 0 := not_frequently.mp hfreq
      obtain ⟨ns₂, hns₂, hq_nz⟩ := extraction_of_frequently_atTop hgt.frequently
      have hqL : ∀ k, ((q (ns₂ k)).1.1 : M) ∈ L_M := fun k ↦ hm_compl _ (hq_nz k) (q (ns₂ k)).2
      have hq_lim : Tendsto (fun k ↦ (q (ns₂ k)).1.1.1) atTop (𝓝 y₁) :=
        hy₁_lim.comp hns₂.tendsto_atTop
      have hy₁L : y₁ ∈ L_M := hiL_ce.isClosed_range.mem_of_tendsto hq_lim (Eventually.of_forall hqL)
      let a_seq : ℕ → E_A'.compl := fun k ↦ ⟨⟨_, hqL k⟩, hm_L _ (hqL k)⟩
      have ha_lim : Tendsto (fun k ↦ (a_seq k : ↥L_M)) atTop (𝓝 ⟨y₁, hy₁L⟩) :=
        tendsto_subtype_rng.mpr hq_lim
      have hy₁A : (⟨y₁, hy₁L⟩ : ↥L_M) ∈ Set.range E_A'.incl := by
        rw [← hpre_val]; exact hy₁M
      obtain ⟨⟨z, hzL⟩, hz_mem, ns₃, hns₃, hz_lim⟩ :=
        H_Ψ.exists_subseq_tendsto_toProd (fun k ↦ σ (q (ns₂ k)).1.2) hy₁A ha_lim
      have hzM : z ∈ X_M := by
        rw [hrange_inclA_L] at hz_mem
        exact (hinter.symm ▸ hz_mem : z ∈ L_M ∩ X_M).2
      refine ⟨z, hzM, ns₁ ∘ ns₂ ∘ ns₃, hns₁.comp (hns₂.comp hns₃),
        (tendsto_subtype_rng.mp hz_lim).congr fun k ↦ ?_⟩
      have hωq : ω (q (ns₂ (ns₃ k))) =
          Ψ (a_seq (ns₃ k), σ (q (ns₂ (ns₃ k))).1.2) := hω_L _ (hqL (ns₃ k))
      change ((Ψ (a_seq (ns₃ k), σ (q (ns₂ (ns₃ k))).1.2) : E_A'.compl) : M) =
        (iCompl (ω (q (ns₂ (ns₃ k)))) : M)
      rw [hωq, hiCompl_coe]
  let Ω₂ : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)) := iCompl.comp Ω
  have hmid_ΦΩ : ∀ m : ↥(X_Mᶜ), Φ (m, 1) = Ω₂ (m, 0) := fun m ↦ by
    change Φ (m, 1) = iCompl (Ω (m, 0)); rw [hΦ₁, hΩ_zero]
  let Ω' : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)) := twoPhaseHomotopy Φ Ω₂ hmid_ΦΩ
  have hΩ'_zero (m : ↥(X_Mᶜ)) : Ω' (m, 0) = m :=
    (twoPhaseHomotopy_zero Φ Ω₂ hmid_ΦΩ m).trans (H_Φ.toProd_zero m)
  have hΩ'_one_mem (m : ↥(X_Mᶜ)) : (Ω' (m, 1) : M) ∈ L_M := by
    rw [twoPhaseHomotopy_one Φ Ω₂ hmid_ΦΩ m]
    change (iCompl (Ω (m, 1)) : M) ∈ L_M
    rw [hiCompl_coe]; exact (Ω (m, 1)).1.2
  have hΩ'_one (l : ↥(X_Mᶜ)) (hl : (l : M) ∈ L_M) : Ω' (l, 1) = l := by
    rw [twoPhaseHomotopy_one Φ Ω₂ hmid_ΦΩ l]
    change iCompl (Ω (l, 1)) = l
    rw [hΩ_L_one l hl]; apply Subtype.ext; exact hiCompl_coe _
  have hΩ'_appr (m : ℕ → ↥(X_Mᶜ)) (t : ℕ → unitInterval) (x₀ : M) (hx₀ : x₀ ∈ X_M)
      (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x₀)) :
      ∃ y₀ ∈ X_M, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Ω' (m (ns k), t (ns k)) : M)) atTop (𝓝 y₀) :=
    twoPhase_approaching Φ Ω₂ hmid_ΦΩ
      (fun m' t' x' hx' hm' ↦ H_Φ.exists_subseq_tendsto_toProd t' hx' hm')
      (fun m' t' x' hx' hm' ↦ hΩ_appr m' t' x' hx' hm') m t x₀ hx₀ hm
  let r : C(↥(X_Mᶜ), ↥(X_Mᶜ)) := ⟨fun m ↦ Ω' (m, 1), Ω'.continuous.comp (continuous_id.prodMk
    continuous_const)⟩
  let S_M : Set ↥(X_Mᶜ) := {m | (m : M) ∈ L_M}
  have hr_idem (m : ↥(X_Mᶜ)) : r (r m) = r m := hΩ'_one (r m) (hΩ'_one_mem m)
  obtain ⟨K, hK_v0, hK_v1, hK_s0, hK_s1, hK_form⟩ :=
    exists_loopCancel_homotopy (S := S_M) Ω' (fun _ ↦ rfl) hΩ'_zero hr_idem
      (fun m hm ↦ hΩ'_one m hm)
  let D' : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)) :=
    twoPhaseHomotopy Ω' ⟨fun p ↦ r (Ω' (p.1, σ p.2)), by fun_prop⟩
      (fun m ↦ by change Ω' (m, 1) = r (Ω' (m, σ 0)); rw [symm_zero]; exact (hr_idem m).symm)
  have hD'_zero (m : ↥(X_Mᶜ)) : D' (m, 0) = m :=
    (twoPhaseHomotopy_zero _ _ _ m).trans (hΩ'_zero m)
  have hD'_one_mem (m : ↥(X_Mᶜ)) : (D' (m, 1) : M) ∈ L_M := by
    rw [twoPhaseHomotopy_one]; change (r (Ω' (m, σ (1 : unitInterval))) : M) ∈ L_M
    exact hΩ'_one_mem _
  have hD'_appr (m : ℕ → ↥(X_Mᶜ)) (s : ℕ → unitInterval) (x₀ : M) (hx₀ : x₀ ∈ X_M)
      (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x₀)) :
      ∃ y₀ ∈ X_M, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (D' (m (ns k), s (ns k)) : M)) atTop (𝓝 y₀) :=
    twoPhase_approaching _ _ _ hΩ'_appr
      (fun m' t' x' hx' hm' ↦ by
        obtain ⟨y₁, hy₁, ns₁, hns₁, hy₁_lim⟩ :=
          hΩ'_appr m' (fun k ↦ σ (t' k)) x' hx' hm'
        obtain ⟨y₀, hy₀, ns₂, hns₂, hy₀_lim⟩ :=
          hΩ'_appr (fun k ↦ Ω' (m' (ns₁ k), σ (t' (ns₁ k)))) (fun _ ↦ 1) y₁ hy₁ hy₁_lim
        exact ⟨y₀, hy₀, ns₁ ∘ ns₂, hns₁.comp hns₂, hy₀_lim⟩)
      m s x₀ hx₀ hm
  obtain ⟨ρ, hρ_mem, hρ_fix, hρ_appr⟩ := retractCubeRelCyl iBar hiBar_pre hh
  let B₀ : Set (↥(X_Mᶜ) × unitInterval × unitInterval) :=
    {q | (q.1 : M) ∈ L_M ∨ q.2.1 = 0 ∨ q.2.1 = 1 ∨ q.2.2 = 0}
  have hB₀_L_cl : IsClosed ({q : ↥B₀ | (q.1.1 : M) ∈ L_M}) :=
    ((hiL_ce.isClosed_range.preimage continuous_subtype_val).preimage continuous_fst).preimage
      continuous_subtype_val
  have hB₀_s0_cl : IsClosed ({q : ↥B₀ | q.1.2.1 = 0}) :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).preimage
      continuous_subtype_val
  have hB₀_s1_cl : IsClosed ({q : ↥B₀ | q.1.2.1 = 1}) :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).preimage
      continuous_subtype_val
  have hB₀_v0_cl : IsClosed ({q : ↥B₀ | q.1.2.2 = 0}) :=
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).preimage
      continuous_subtype_val
  classical
  let gFun : ↥B₀ → ↥(X_Mᶜ) := fun q ↦
    if hL : (q.1.1 : M) ∈ L_M then K ((⟨q.1.1, hL⟩, q.1.2.1), q.1.2.2)
    else if q.1.2.2 = 0 then D' (q.1.1, q.1.2.1)
    else if q.1.2.1 = 0 then q.1.1
    else D' (q.1.1, 1)
  have hg_L (q : ↥B₀) (hqL : (q.1.1 : M) ∈ L_M) :
      gFun q = K ((⟨q.1.1, hqL⟩, q.1.2.1), q.1.2.2) := by dsimp [gFun]; split_ifs; rfl
  have hg_v0 (q : ↥B₀) (hq0 : q.1.2.2 = 0) : gFun q = D' (q.1.1, q.1.2.1) := by
    dsimp [gFun]; split_ifs with hL
    · rw [hq0, hK_v0]
    · rfl
  have hg_s0 (q : ↥B₀) (hq0 : q.1.2.1 = 0) : gFun q = q.1.1 := by
    dsimp [gFun]; split_ifs with hL hv0
    · rw [hq0, hK_s0]
    · rw [hq0, hD'_zero]
    · rfl
  have hg_s1 (q : ↥B₀) (hq1 : q.1.2.1 = 1) : gFun q = D' (q.1.1, 1) := by
    dsimp [gFun]; split_ifs with hL hv0 hs0
    · rw [hq1, hK_s1]
      have hD1 : D' (q.1.1, 1) = q.1.1 := by
        rw [twoPhaseHomotopy_one]; change r (Ω' (q.1.1, σ (1 : unitInterval))) = q.1.1
        rw [symm_one, hΩ'_zero]; exact hΩ'_one q.1.1 hL
      exact hD1.symm
    · rw [hq1]
    · norm_num [hq1] at hs0
    · rfl
  have hg_cont : Continuous gFun := by
    let F1 : Set ↥B₀ := {q | (q.1.1 : M) ∈ L_M}
    let F2 : Set ↥B₀ := {q | q.1.2.2 = 0}
    let F3 : Set ↥B₀ := {q | q.1.2.1 = 0}
    let F4 : Set ↥B₀ := {q | q.1.2.1 = 1}
    have hcov : F1 ∪ F2 ∪ F3 ∪ F4 = Set.univ := by
      ext q; simp only [F1, F2, F3, F4, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases q.2 with h1 | h2 | h3 | h4 <;> tauto
    have hc1 : ContinuousOn gFun F1 := continuousOn_iff_continuous_domRestrict.mpr <|
      (K.continuous.comp (((((continuous_fst.comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk fun q : ↥F1 ↦ q.2).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val)))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val))))).congr fun q ↦ (hg_L q.1 q.2).symm
    have hc2 : ContinuousOn gFun F2 :=
      (D'.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).continuousOn.congr
        hg_v0
    have hc3 : ContinuousOn gFun F3 :=
      (continuous_fst.comp continuous_subtype_val).continuousOn.congr hg_s0
    have hc4 : ContinuousOn gFun F4 :=
      (D'.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        continuous_const)).continuousOn.congr hg_s1
    rw [continuous_iff_isClosed]; intro K_cl hK_cl
    have heq : gFun ⁻¹' K_cl = (F1 ∩ gFun ⁻¹' K_cl) ∪ (F2 ∩ gFun ⁻¹' K_cl) ∪
        (F3 ∩ gFun ⁻¹' K_cl) ∪ (F4 ∩ gFun ⁻¹' K_cl) := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right,
        ← union_inter_distrib_right, hcov, univ_inter]
    exact heq ▸ (((hc1.preimage_isClosed_of_isClosed hB₀_L_cl hK_cl).union
      (hc2.preimage_isClosed_of_isClosed hB₀_v0_cl hK_cl)).union
      (hc3.preimage_isClosed_of_isClosed hB₀_s0_cl hK_cl)).union
      (hc4.preimage_isClosed_of_isClosed hB₀_s1_cl hK_cl)
  let gB : C(↥B₀, ↥(X_Mᶜ)) := ⟨gFun, hg_cont⟩
  have hρ_B₀ (q : (↥(X_Mᶜ) × unitInterval) × unitInterval) :
      ((eComplM (ρ ((eComplM.symm q.1.1, q.1.2), q.2)).1,
        (ρ ((eComplM.symm q.1.1, q.1.2), q.2)).2) : ↥(X_Mᶜ) × unitInterval × unitInterval) ∈ B₀ :=
    hρ_mem ((eComplM.symm q.1.1, q.1.2), q.2)
  let ρProj : C((↥(X_Mᶜ) × unitInterval) × unitInterval, ↥B₀) :=
    ⟨fun q ↦ ⟨(eComplM (ρ ((eComplM.symm q.1.1, q.1.2), q.2)).1,
      (ρ ((eComplM.symm q.1.1, q.1.2), q.2)).2), hρ_B₀ q⟩,
      ((eComplM.continuous.comp (continuous_fst.comp (ρ.continuous.comp
        (((eComplM.symm.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))).prodMk
        (continuous_snd.comp (ρ.continuous.comp
        (((eComplM.symm.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))).subtype_mk _⟩
  let G : C((↥(X_Mᶜ) × unitInterval) × unitInterval, ↥(X_Mᶜ)) := gB.comp ρProj
  let Θ : C(↥(X_Mᶜ) × unitInterval, ↥(X_Mᶜ)) :=
    ⟨fun p ↦ G ((p.1, p.2), 1), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hΘ_zero (m : ↥(X_Mᶜ)) : Θ (m, 0) = m := by
    have hfix : ρ ((eComplM.symm m, 0), 1) = (eComplM.symm m, 0, 1) :=
      hρ_fix (eComplM.symm m) 0 1 (Or.inr (Or.inl rfl))
    have hp : ρProj ((m, 0), 1) = ⟨(m, 0, 1), Or.inr (Or.inl rfl)⟩ := Subtype.ext <| Prod.ext
      (by dsimp [ρProj]; rw [hfix]; simp) (by dsimp [ρProj]; rw [hfix])
    change gB (ρProj ((m, 0), 1)) = m
    rw [hp]; exact hg_s0 ⟨(m, 0, 1), Or.inr (Or.inl rfl)⟩ rfl
  have hΘ_one_mem (m : ↥(X_Mᶜ)) : (Θ (m, 1) : M) ∈ L_M := by
    have hfix : ρ ((eComplM.symm m, 1), 1) = (eComplM.symm m, 1, 1) :=
      hρ_fix (eComplM.symm m) 1 1 (Or.inr (Or.inr (Or.inl rfl)))
    have hp : ρProj ((m, 1), 1) = ⟨(m, 1, 1), Or.inr (Or.inr (Or.inl rfl))⟩ := Subtype.ext <|
      Prod.ext (by dsimp [ρProj]; rw [hfix]; simp) (by dsimp [ρProj]; rw [hfix])
    change (gB (ρProj ((m, 1), 1)) : M) ∈ L_M
    rw [hp]; change (gFun ⟨(m, 1, 1), Or.inr (Or.inr (Or.inl rfl))⟩ : M) ∈ L_M
    rw [hg_s1 ⟨(m, 1, 1), Or.inr (Or.inr (Or.inl rfl))⟩ rfl]
    exact hD'_one_mem m
  have hΘ_fix (l : ↥(X_Mᶜ)) (s : unitInterval) (hl : (l : M) ∈ L_M) : Θ (l, s) = l := by
    have hfix : ρ ((eComplM.symm l, s), 1) = (eComplM.symm l, s, 1) :=
      hρ_fix (eComplM.symm l) s 1 (Or.inl hl)
    have hp : ρProj ((l, s), 1) = ⟨(l, s, 1), Or.inl hl⟩ := Subtype.ext <| Prod.ext
      (by dsimp [ρProj]; rw [hfix]; simp) (by dsimp [ρProj]; rw [hfix])
    change gB (ρProj ((l, s), 1)) = l
    rw [hp]; change gFun ⟨(l, s, 1), Or.inl hl⟩ = l
    rw [hg_L ⟨(l, s, 1), Or.inl hl⟩ hl, hK_v1]
  have hΘ_appr : IsApproachingMap ((Set.range E_X'.incl) ×ˢ (Set.univ : Set unitInterval))
      (Set.range E_X'.incl) (Θ.comp ((complProdUnivHomeomorph (Set.range E_X'.incl)).symm :
        C(↥(((Set.range E_X'.incl) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥(X_Mᶜ) × unitInterval))) := by
    rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m s x₀ hx₀ hm
    obtain ⟨y₁, hy₁, s₁, v₁, ns₁, hns₁, hy₁_lim, hsv_lim⟩ :=
      hρ_appr (fun k ↦ eComplM.symm (m k)) s (fun _ ↦ 1) x₀ (hX_M_eq2 ▸ hx₀) hm
    have hy₁M : y₁ ∈ X_M := hX_M_eq2.symm ▸ hy₁
    let q : ℕ → ↥B₀ := fun j ↦ ρProj ((m (ns₁ j), s (ns₁ j)), 1)
    have hq_lim : Tendsto (fun j ↦ (q j).1.1.1) atTop (𝓝 y₁) := hy₁_lim
    by_cases hL : ∃ᶠ j in atTop, ((q j).1.1 : M) ∈ L_M
    · obtain ⟨ns₂, hns₂, hqL⟩ := extraction_of_frequently_atTop hL
      have hsub1 : ∀ j, ∃ t₁ t₂ : unitInterval,
          gFun (q (ns₂ j)) = Ω' (Ω' ((q (ns₂ j)).1.1, t₁), t₂) ∨
          gFun (q (ns₂ j)) = r (Ω' ((q (ns₂ j)).1.1, t₁)) := fun j ↦ by
        rw [hg_L _ (hqL j)]
        rcases hK_form ⟨(q (ns₂ j)).1.1, hqL j⟩ (q (ns₂ j)).1.2.1 (q (ns₂ j)).1.2.2 with
          ⟨t₁, t₂, ht⟩ | ⟨t₁, ht⟩
        · exact ⟨t₁, t₂, Or.inl ht⟩
        · exact ⟨t₁, 0, Or.inr ht⟩
      choose t₁ t₂ ht_or using hsub1
      by_cases hleft : ∃ᶠ j in atTop, gFun (q (ns₂ j)) = Ω' (Ω' ((q (ns₂ j)).1.1, t₁ j), t₂ j)
      · obtain ⟨ns₃, hns₃, hΩ₂⟩ := extraction_of_frequently_atTop hleft
        obtain ⟨y₂, hy₂, ns₄, hns₄, hy₂_lim⟩ :=
          hΩ'_appr (fun k ↦ (q (ns₂ (ns₃ k))).1.1) (fun k ↦ t₁ (ns₃ k)) y₁ hy₁M
            ((hq_lim.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop)
        obtain ⟨y₃, hy₃, ns₅, hns₅, hy₃_lim⟩ :=
          hΩ'_appr (fun k ↦ Ω' ((q (ns₂ (ns₃ (ns₄ k)))).1.1, t₁ (ns₃ (ns₄ k))))
            (fun k ↦ t₂ (ns₃ (ns₄ k))) y₂ hy₂ hy₂_lim
        exact ⟨y₃, hy₃, ns₁ ∘ ns₂ ∘ ns₃ ∘ ns₄ ∘ ns₅,
          hns₁.comp (hns₂.comp (hns₃.comp (hns₄.comp hns₅))),
          hy₃_lim.congr fun k ↦ congrArg Subtype.val (hΩ₂ (ns₄ (ns₅ k))).symm⟩
      · have hright : ∀ᶠ j in atTop, gFun (q (ns₂ j)) = r (Ω' ((q (ns₂ j)).1.1, t₁ j)) := by
          filter_upwards [not_frequently.mp hleft] with j hj
          exact (ht_or j).resolve_left hj
        obtain ⟨ns₃, hns₃, hrΩ⟩ := extraction_of_frequently_atTop hright.frequently
        obtain ⟨y₂, hy₂, ns₄, hns₄, hy₂_lim⟩ :=
          hΩ'_appr (fun k ↦ (q (ns₂ (ns₃ k))).1.1) (fun k ↦ t₁ (ns₃ k)) y₁ hy₁M
            ((hq_lim.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop)
        obtain ⟨y₃, hy₃, ns₅, hns₅, hy₃_lim⟩ :=
          hΩ'_appr (fun k ↦ Ω' ((q (ns₂ (ns₃ (ns₄ k)))).1.1, t₁ (ns₃ (ns₄ k))))
            (fun _ ↦ 1) y₂ hy₂ hy₂_lim
        exact ⟨y₃, hy₃, ns₁ ∘ ns₂ ∘ ns₃ ∘ ns₄ ∘ ns₅,
          hns₁.comp (hns₂.comp (hns₃.comp (hns₄.comp hns₅))),
          hy₃_lim.congr fun k ↦ congrArg Subtype.val (hrΩ (ns₄ (ns₅ k))).symm⟩
    · have hnotL : ∀ᶠ j in atTop, ¬ ((q j).1.1 : M) ∈ L_M := not_frequently.mp hL
      obtain ⟨ns₂, hns₂, hqnL⟩ := extraction_of_frequently_atTop hnotL.frequently
      have hsub2 : ∀ j, ∃ t : unitInterval,
          gFun (q (ns₂ j)) = D' ((q (ns₂ j)).1.1, t) ∨ gFun (q (ns₂ j)) = (q (ns₂ j)).1.1 :=
        fun j ↦ by
          dsimp only [gFun]
          split_ifs with hL
          · exact absurd hL (hqnL j)
          · exact ⟨_, Or.inl rfl⟩
          · exact ⟨0, Or.inr rfl⟩
          · exact ⟨1, Or.inl rfl⟩
      choose s_seq hs_or using hsub2
      by_cases hDfreq : ∃ᶠ j in atTop, gFun (q (ns₂ j)) = D' ((q (ns₂ j)).1.1, s_seq j)
      · obtain ⟨ns₃, hns₃, hDq⟩ := extraction_of_frequently_atTop hDfreq
        obtain ⟨y₂, hy₂, ns₄, hns₄, hy₂_lim⟩ :=
          hD'_appr (fun k ↦ (q (ns₂ (ns₃ k))).1.1) (fun k ↦ s_seq (ns₃ k)) y₁ hy₁M
            ((hq_lim.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop)
        exact ⟨y₂, hy₂, ns₁ ∘ ns₂ ∘ ns₃ ∘ ns₄,
          hns₁.comp (hns₂.comp (hns₃.comp hns₄)),
          hy₂_lim.congr fun k ↦ congrArg Subtype.val (hDq (ns₄ k)).symm⟩
      · have hq_id : ∀ᶠ j in atTop, gFun (q (ns₂ j)) = (q (ns₂ j)).1.1 := by
          filter_upwards [not_frequently.mp hDfreq] with j hj
          exact (hs_or j).resolve_left hj
        obtain ⟨ns₃, hns₃, hqeq⟩ := extraction_of_frequently_atTop hq_id.frequently
        exact ⟨y₁, hy₁M, ns₁ ∘ ns₂ ∘ ns₃, hns₁.comp (hns₂.comp hns₃),
          ((hq_lim.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop).congr fun k ↦
            congrArg Subtype.val (hqeq k).symm⟩
  exact (isFdrEmbedding_iff i).mpr ⟨hi_ce, ⟨{
    ambient := M
    isAr := hM_ar
    inclX := inclX
    isClosedEmbedding_inclX := hiX_ce
    negX := hX_M_neg
    subAr := L_M
    isClosed_subAr := hiL_ce.isClosed_range
    isAr_subAr := hL_M_ar
    subAr_inter_range := hinter
    negA := hnegA
    Phi := Θ
    approaching_Phi := hΘ_appr
    Phi_zero := hΘ_zero
    Phi_one_mem_subAr := hΘ_one_mem
    Phi_fixed := fun m s hm ↦ hΘ_fix m s hm }⟩⟩

end Theorem313

section Corollary314

/-- **Corollary 3.16(1)** (`WC_is_fdr_cor`, `fSh_frac.tex:1280-1282`): a closed embedding homotopic
to an FDR-embedding is itself an FDR-embedding. -/
theorem IsFdrEmbedding.of_homotopic {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace A] [MetrizableSpace X] {i i' : C(A, X)} (hi : IsFdrEmbedding i)
    (hi' : Topology.IsClosedEmbedding i') (h : ContinuousMap.Homotopic i i') :
    IsFdrEmbedding i' :=
  (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv i').mpr
    ⟨hi', hi.isFineShapeEquiv.of_homotopic h⟩

/-- **Corollary 3.16(2)** (`WC_is_fdr_cor`, `fSh_frac.tex:1284-1286`): 2-out-of-3 property for
FDR-embeddings among closed embeddings of metrizable spaces. -/
theorem isFdrEmbedding_two_of_three {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    {i : C(X, Y)} {j : C(Y, Z)} (hi : Topology.IsClosedEmbedding i)
    (hj : Topology.IsClosedEmbedding j) :
    (IsFdrEmbedding i → IsFdrEmbedding j → IsFdrEmbedding (j.comp i)) ∧
    (IsFdrEmbedding i → IsFdrEmbedding (j.comp i) → IsFdrEmbedding j) ∧
    (IsFdrEmbedding j → IsFdrEmbedding (j.comp i) → IsFdrEmbedding i) :=
  ⟨fun hi_fdr hj_fdr ↦ hi_fdr.comp hj_fdr,
   fun hi_fdr hji_fdr ↦ (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv j).mpr
     ⟨hj, hi_fdr.isFineShapeEquiv.of_comp_left hji_fdr.isFineShapeEquiv⟩,
   fun hj_fdr hji_fdr ↦ (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv i).mpr
     ⟨hi, hj_fdr.isFineShapeEquiv.of_comp_right hji_fdr.isFineShapeEquiv⟩⟩

/-- **Corollary 3.16(3)** (`WC_is_fdr_cor`, `fSh_frac.tex:1288`): any retract of an FDR-embedding
between metrizable spaces is an FDR-embedding. -/
theorem IsFdrEmbedding.of_retract {A B X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace A] [MetrizableSpace B]
    [MetrizableSpace X] [MetrizableSpace Y] {g : C(A, B)} {f : C(X, Y)}
    {i : C(A, X)} {r : C(X, A)} {j : C(B, Y)} {s : C(Y, B)}
    (hri : r.comp i = ContinuousMap.id A) (hsj : s.comp j = ContinuousMap.id B)
    (hfi : f.comp i = j.comp g) (hgr : g.comp r = s.comp f)
    (hf : IsFdrEmbedding f) : IsFdrEmbedding g := by
  have hi_ce : Topology.IsClosedEmbedding i :=
    isClosedEmbedding_of_comp_eq_id hri
  have hg_ce : Topology.IsClosedEmbedding g := by
    have hj_inj : Function.Injective j :=
      (Function.HasLeftInverse.injective ⟨s, fun b ↦ DFunLike.congr_fun hsj b⟩)
    have hcomp : Topology.IsClosedEmbedding (j.comp g) := by
      rw [← hfi]; exact hf.isClosedEmbedding.comp hi_ce
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap g.continuous
      (fun a₁ a₂ h ↦ hcomp.injective (by simp [h])) fun C hC ↦ ?_
    rw [← hj_inj.preimage_image (g '' C), ← Set.image_comp]
    exact (hcomp.isClosedMap C hC).preimage j.continuous
  exact (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv g).mpr
    ⟨hg_ce, hf.isFineShapeEquiv.of_retract hri hsj hfi hgr⟩

end Corollary314

end Papers.arxiv_2311_11624

