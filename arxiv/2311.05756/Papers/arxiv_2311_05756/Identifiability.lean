module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Vinas, Arash A. Amini, "Step and
   Smooth Decompositions as Topological Clustering", arXiv:2311.05756,
   https://arxiv.org/abs/2311.05756. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2311_05756.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Step and Smooth Decompositions: Identifiability Theory

Finite-sample and asymptotic identifiability guarantees for $y_i = f^*(x_i) + \mu^*_{z_i^*}$
(`arXiv:2311.05756`).

## Main declarations

* `eq_zstar_of_eq_zhat`: cluster refinement (`supp2.tex:17-80`, `path.tex`) via walk-length
  induction and greedy shortcut jumps $\phi(r)$ / $\{(u_q, v_q)\}_{q=1}^Q$.
* `zeroMisclassificationUpToPerm_of_refinement`, `zeroMisclassificationUpToPerm_of_connected`:
  pigeonhole permutation recovery (`supp2.tex:85-87`).
* `clusterRecovery_of_isRecoverySolution`, `clusterRecovery_of_isMeanRecoverySolution`,
  `clusterRecovery_fin_one`: cluster recovery (`arxiv.tex:374-383`) and `M = 1`.
* `levelRecovery_of_isMeanRecoverySolution`, `levelRecovery_of_isZeroMeanRecoverySolution`:
  level-deviation bounds (`arxiv.tex:386-392, 419-425`, `supp2.tex:122-150`).
* `asymptoticIdentifiability`, `asymptoticIdentifiability_of_bounded_numClasses`,
  `asymptoticIdentifiability_of_lipschitz`: asymptotic identifiability (`arxiv.tex:432-458`).
* `exists_nondegenerate_recovery_witness`,
  `exists_counterexample_clusterRecovery_without_surjective`,
  `exists_counterexample_levelRecovery_without_perm`: non-vacuity and errata counterexamples.
-/

public section

namespace Papers.arxiv_2311_05756

open Filter Topology
open scoped BigOperators

section PathShortcutAndMisclassification

private noncomputable def lastIndexOfLabel {n M : ℕ} (L : ℕ) (v : ℕ → Fin n)
    (zhat : Fin n → Fin M) (r : Fin M) : ℕ :=
  let s := (Finset.range (L + 1)).filter fun t ↦ zhat (v t) = r
  if h : s.Nonempty then s.max' h else 0

private lemma lastIndexOfLabel_spec {n M : ℕ} (L : ℕ) {v : ℕ → Fin n}
    {zhat : Fin n → Fin M} {t₀ : ℕ} (ht₀ : t₀ ≤ L) {r : Fin M} (hr : zhat (v t₀) = r) :
    t₀ ≤ lastIndexOfLabel L v zhat r ∧ lastIndexOfLabel L v zhat r ≤ L ∧
      zhat (v (lastIndexOfLabel L v zhat r)) = r := by
  classical
  have hmem : t₀ ∈ (Finset.range (L + 1)).filter fun k ↦ zhat (v k) = r :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
  dsimp only [lastIndexOfLabel]; split_ifs with h
  · have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
    exact ⟨Finset.le_max' _ t₀ hmem, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1), hm.2⟩
  · exact absurd ⟨t₀, hmem⟩ h

private noncomputable def shortcutIndices {n M : ℕ} (L : ℕ) (v : ℕ → Fin n)
    (zhat : Fin n → Fin M) (huniq : ∀ k, 0 < k → k < L → zhat (v k) ≠ zhat (v L))
    (t : ℕ) (ht : t < L) : List ℕ :=
  if hlast : t + 1 = L then [t]
  else
    let t' := lastIndexOfLabel L v zhat (zhat (v (t + 1)))
    have hsp := lastIndexOfLabel_spec L (v := v) (zhat := zhat) (t₀ := t + 1) (by omega) rfl
    have ht' : t' < L := by
      by_contra hnot
      have heq : t' = L := by have := hsp.2.1; omega
      have hzt' : zhat (v t') = zhat (v (t + 1)) := hsp.2.2
      rw [heq] at hzt'
      exact huniq (t + 1) (by omega) (by omega) hzt'.symm
    t :: shortcutIndices L v zhat huniq t' ht'
termination_by L - t
decreasing_by
  have := (lastIndexOfLabel_spec L (v := v) (zhat := zhat) (t₀ := t + 1) (by omega) rfl).1; omega

private def IsShortcutSeq {n M : ℕ} (L : ℕ) (v : ℕ → Fin n) (zhat : Fin n → Fin M)
    (t : ℕ) (js : List ℕ) : Prop :=
  ∃ hpos : 0 < js.length, (∀ s ∈ js, t ≤ s ∧ s < L) ∧ js[0]'hpos = t ∧
    js[js.length - 1]'(Nat.sub_lt hpos Nat.one_pos) + 1 = L ∧
    ∀ q (hq : q + 1 < js.length), js[q] + 1 ≤ js[q + 1] ∧
      js[q + 1] = lastIndexOfLabel L v zhat (zhat (v (js[q] + 1)))

private lemma shortcutIndices_spec {n M : ℕ} (L : ℕ) (v : ℕ → Fin n)
    (zhat : Fin n → Fin M) (huniq : ∀ k, 0 < k → k < L → zhat (v k) ≠ zhat (v L))
    (t : ℕ) (ht : t < L) : IsShortcutSeq L v zhat t (shortcutIndices L v zhat huniq t ht) := by
  fun_induction shortcutIndices L v zhat huniq t ht with
  | case1 t ht hlast =>
    refine ⟨by simp, fun s hs ↦ ?_, rfl, by simpa using hlast, fun q hq ↦ by simp at hq⟩
    simp only [List.mem_singleton] at hs; subst hs; exact ⟨le_rfl, ht⟩
  | case2 t ht hlast t' hsp ht' ih =>
    rcases ih with ⟨hpos', hmem', hhead', hlast', hlink'⟩
    refine ⟨by simp, fun s hs ↦ ?_, rfl, ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      exacts [⟨le_rfl, ht⟩, ⟨by have := hmem' s hs; have := hsp.1; omega, (hmem' s hs).2⟩]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos'.ne'; simpa [hm] using hlast'
    · cases q with
      | zero => simpa [hhead'] using ⟨hsp.1, rfl⟩
      | succ q' => exact hlink' q' (by simpa using hq)

private lemma sum_shortcut_sub_eq {Y : Type*} [AddCommGroup Y] (js : List ℕ)
    (hpos : 0 < js.length) (a : ℕ → Y)
    (hlink : ∀ q (hq : q + 1 < js.length), a js[q + 1] = a (js[q] + 1)) :
    ∑ q : Fin js.length, (a js[q] - a (js[q] + 1)) =
      a (js[0]'hpos) - a (js[js.length - 1]'(Nat.sub_lt hpos Nat.one_pos) + 1) := by
  have hmap : ∀ l : List ℕ, (hl : 0 < l.length) →
      (∀ q (hq : q + 1 < l.length), a l[q + 1] = a (l[q] + 1)) →
      (l.map fun s ↦ a s - a (s + 1)).sum =
        a (l[0]'hl) - a (l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos) + 1) := by
    intro l hl hlk; induction l with
    | nil => simp at hl
    | cons s rest ih =>
      cases rest with
      | nil => simp
      | cons s' rest' =>
        have hfirst : a s' = a (s + 1) := hlk 0 (by simp)
        rw [List.map_cons, List.sum_cons, ih (by simp) fun q hq ↦ hlk (q + 1) (by simpa using hq)]
        simp only [List.getElem_cons_zero, List.length_cons, Nat.add_one_sub_one,
          List.getElem_cons_succ, hfirst]; abel
  have hsum : ∑ q : Fin js.length, (a js[q] - a (js[q] + 1)) =
      (js.map fun s ↦ a s - a (s + 1)).sum := by
    simpa only [Fin.getElem_fin] using Fin.sum_univ_fun_getElem js (fun s ↦ a s - a (s + 1))
  exact hsum.trans (hmap js hpos hlink)

private lemma shortcut_labels_injective {n M : ℕ} (L : ℕ) {v : ℕ → Fin n}
    {zhat : Fin n → Fin M} {js : List ℕ} (hmem : ∀ s ∈ js, s < L)
    (hlink : ∀ q (hq : q + 1 < js.length),
      js[q] + 1 ≤ js[q + 1] ∧ js[q + 1] = lastIndexOfLabel L v zhat (zhat (v (js[q] + 1)))) :
    Function.Injective (fun q : Fin js.length ↦ zhat (v (js[q] + 1))) := by
  have hmono : ∀ ⦃a b : ℕ⦄ (hab : a ≤ b) (hb : b < js.length),
      js[a]'(Nat.lt_of_le_of_lt hab hb) ≤ js[b] := by
    intro a b hab hb; induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      exacts [le_rfl, (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hb)).trans
        (Nat.le_of_succ_le (hlink b hb).1)]
  have hlt_ne : ∀ (a b : ℕ) (hab : a < b) (hb : b < js.length),
      zhat (v (js[a]'(hab.trans hb) + 1)) ≠ zhat (v (js[b] + 1)) := fun a b hab hb hEq ↦ by
    have hklt : lastIndexOfLabel L v zhat (zhat (v (js[a]'(hab.trans hb) + 1))) < js[b] + 1 :=
      (hlink a ((Nat.add_one_le_iff.mpr hab).trans_lt hb)).2 ▸
        Nat.lt_succ_of_le (hmono (Nat.add_one_le_iff.mpr hab) hb)
    have hle := (lastIndexOfLabel_spec L (Nat.succ_le_of_lt (hmem _ (List.getElem_mem hb)))
      hEq.symm).1
    omega
  intro q₁ q₂ heq; rcases lt_trichotomy q₁.1 q₂.1 with hlt | heqVal | hgt
  exacts [absurd heq (hlt_ne q₁.1 q₂.1 hlt q₂.2), Fin.ext heqVal,
    absurd heq.symm (hlt_ne q₂.1 q₁.1 hgt q₁.2)]

private lemma getVert_mem_take_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {T k : ℕ} (hk : k ≤ T) (hkp : k ≤ p.length) :
    p.getVert k ∈ (p.take T).support :=
  SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
    ⟨k, by rw [p.take_getVert, Nat.min_eq_right hk], by rw [p.take_length]; exact le_min hk hkp⟩

private lemma getVert_mem_drop_one_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {k : ℕ} (hk0 : 0 < k) (hkp : k ≤ p.length) :
    p.getVert k ∈ (p.drop 1).support :=
  SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
    ⟨k - 1, by rw [p.drop_getVert]; congr 1; omega, by rw [p.drop_length]; omega⟩

/-- If `zstar : Fin n → Fin M` is surjective and `zhat` refines `zstar`, then by the finite
pigeonhole principle `zhat` agrees with `zstar` up to a permutation of `Fin M`. -/
theorem zeroMisclassificationUpToPerm_of_refinement {n M : ℕ} {zhat zstar : Fin n → Fin M}
    (hz : Function.Surjective zstar)
    (href : ∀ i j : Fin n, zhat i = zhat j → zstar i = zstar j) :
    ZeroMisclassificationUpToPerm zhat zstar := by
  classical
  choose idx hidx using hz
  have hbij : Function.Bijective (fun k ↦ zhat (idx k)) :=
    Finite.injective_iff_bijective.mp fun k₁ k₂ hf ↦ by
      simpa [hidx] using href (idx k₁) (idx k₂) hf
  let e := Equiv.ofBijective _ hbij
  refine (zeroMisclassificationUpToPerm_iff ..).mpr ⟨e.symm, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hbij.2 (zhat i)
  have hσ : e.symm (zhat i) = k := by rw [← hk]; exact e.symm_apply_apply k
  rw [hσ, ← href (idx k) i hk, hidx k]

section
variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]

private lemma eq_zstar_endpoints_of_walk {n M : ℕ} {x : Fin n → X} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) {g : X → Y}
    (hg : g ∈ ModulusClass X Y (fun t ↦ 2 * ω t))
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hdiff : ∀ i : Fin n, g (x i) = μstar (zstar i) - μhat (zhat i))
    {γ ρ : ℝ} (hgap : ∀ k ℓ : Fin M, k ≠ ℓ → γ ≤ ‖μstar k - μstar ℓ‖)
    (hωρ : 2 * ω ρ < γ / M) {T : ℕ}
    (ih : ∀ {u v : Fin n} (w : (neighborGraph x ρ).Walk u v), w.length ≤ T →
      ∀ i ∈ w.support, ∀ j ∈ w.support, zhat i = zhat j → zstar i = zstar j)
    {a b : Fin n} (p : (neighborGraph x ρ).Walk a b) (hp : p.length = T + 1)
    (hzab : zhat a = zhat b) : zstar a = zstar b := by
  by_contra hne_star
  have htake := ih (p.take T) (p.take_length T ▸ Nat.min_le_left _ _)
  have hdrop := ih (p.drop 1) (by rw [p.drop_length, hp]; omega)
  have huniq : ∀ k, 0 < k → k < p.length → zhat (p.getVert k) ≠ zhat (p.getVert p.length) :=
    fun k hk0 hkL hzk ↦ hne_star
      ((htake a (p.take T).start_mem_support _ (getVert_mem_take_support p (by omega) hkL.le)
        (by rw [p.getVert_length] at hzk; exact hzab.trans hzk.symm)).trans
      (hdrop _ (getVert_mem_drop_one_support p hk0 hkL.le) b (p.drop 1).end_mem_support
        (by rwa [p.getVert_length] at hzk)))
  have hLpos : 0 < p.length := by omega
  let js := shortcutIndices p.length p.getVert zhat huniq 0 hLpos
  obtain ⟨hpos, hjs_mem, hjs_head, hjs_last, hjs_link⟩ :=
    shortcutIndices_spec p.length p.getVert zhat huniq 0 hLpos
  have hQleM : js.length ≤ M := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _
      (shortcut_labels_injective p.length (fun s hs ↦ (hjs_mem s hs).2) hjs_link)
  have hzq : ∀ q (hq : q + 1 < js.length),
      zhat (p.getVert js[q + 1]) = zhat (p.getVert (js[q] + 1)) := fun q hq ↦ by
    have hlt : js[q] < p.length := (hjs_mem _ (List.getElem_mem (Nat.lt_of_succ_lt hq))).2
    rw [(hjs_link q hq).2, (lastIndexOfLabel_spec p.length (v := p.getVert) (zhat := zhat)
      (t₀ := js[q] + 1) (Nat.succ_le_of_lt hlt) rfl).2.2]
  have hlink_star : ∀ q (hq : q + 1 < js.length),
      μstar (zstar (p.getVert js[q + 1])) = μstar (zstar (p.getVert (js[q] + 1))) := fun q hq ↦ by
    have hq2 : js[q + 1] < p.length := (hjs_mem _ (List.getElem_mem hq)).2
    have hq1 : js[q] + 1 < p.length := (hjs_link q hq).1.trans_lt hq2
    rw [htake _ (getVert_mem_take_support p (by omega) hq2.le)
      _ (getVert_mem_take_support p (by omega) hq1.le) (hzq q hq)]
  have hsum_hat : ∑ q : Fin js.length,
      (μhat (zhat (p.getVert js[q])) - μhat (zhat (p.getVert (js[q] + 1)))) = 0 := by
    rw [sum_shortcut_sub_eq js hpos (fun t ↦ μhat (zhat (p.getVert t)))
      (fun q hq ↦ by rw [hzq q hq]), hjs_head, hjs_last, p.getVert_zero,
      p.getVert_length, hzab, sub_self]
  have hsum_star : ∑ q : Fin js.length,
      (μstar (zstar (p.getVert js[q])) - μstar (zstar (p.getVert (js[q] + 1)))) =
        μstar (zstar a) - μstar (zstar b) := by
    rw [sum_shortcut_sub_eq js hpos (fun t ↦ μstar (zstar (p.getVert t))) hlink_star,
      hjs_head, hjs_last, p.getVert_zero, p.getVert_length]
  have hvec : μstar (zstar a) - μstar (zstar b) =
      ∑ q : Fin js.length, (g (x (p.getVert js[q])) - g (x (p.getVert (js[q] + 1)))) := by
    rw [← sub_zero (μstar (zstar a) - μstar (zstar b)), ← hsum_hat, ← hsum_star,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [hdiff (p.getVert js[q]), hdiff (p.getVert (js[q] + 1))]; abel
  have : NeZero js.length := ⟨hpos.ne'⟩
  have hnorm_lt : ‖μstar (zstar a) - μstar (zstar b)‖ < (js.length : ℝ) * (γ / M) := by
    rw [hvec]; refine (norm_sum_le _ _).trans_lt ?_
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun (q : Fin js.length) _ ↦
        (((mem_modulusClass_iff.mp hg) _ _).trans (mul_le_mul_of_nonneg_left (hω.mono dist_nonneg
          (neighborGraph_adj.mp (p.adj_getVert_succ
            (hjs_mem _ (List.getElem_mem q.2)).2)).2) (by norm_num))).trans_lt hωρ
  have h0γM : 0 < γ / M := lt_of_le_of_lt (mul_nonneg (by norm_num)
    (hω.nonneg (dist_nonneg.trans (neighborGraph_adj.mp (p.adj_getVert_succ hLpos)).2))) hωρ
  have hQle : (js.length : ℝ) * (γ / M) ≤ γ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQleM) h0γM.le).trans_eq
      (mul_div_cancel₀ γ (Nat.cast_pos.mpr (lt_of_lt_of_le hpos hQleM)).ne')
  have hgap_ab := hgap (zstar a) (zstar b) hne_star; linarith

private theorem eq_zstar_of_walk_length_le {n M : ℕ} {x : Fin n → X} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) {g : X → Y}
    (hg : g ∈ ModulusClass X Y (fun t ↦ 2 * ω t))
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hdiff : ∀ i : Fin n, g (x i) = μstar (zstar i) - μhat (zhat i))
    {γ ρ : ℝ} (hgap : ∀ k ℓ : Fin M, k ≠ ℓ → γ ≤ ‖μstar k - μstar ℓ‖)
    (hωρ : 2 * ω ρ < γ / M) (T : ℕ) :
    ∀ {a b : Fin n} (p : (neighborGraph x ρ).Walk a b), p.length ≤ T →
      ∀ i ∈ p.support, ∀ j ∈ p.support, zhat i = zhat j → zstar i = zstar j := by
  induction T with
  | zero =>
    intro a b p hp i hi j hj _
    cases SimpleGraph.Walk.length_eq_zero_iff.mp (Nat.le_zero.mp hp)
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hi hj; rw [hi, hj]
  | succ T ih =>
    intro a b p hp i hi j hj hzij
    rcases lt_or_eq_of_le hp with hpLt | hpEq
    · exact ih p (Nat.lt_succ_iff.mp hpLt) i hi j hj hzij
    · obtain ⟨ti, rfl, hti⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
      obtain ⟨tj, rfl, htj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hj
      clear hi hj; wlog hle : ti ≤ tj generalizing ti tj
      · exact (this tj htj ti hti hzij.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · by_cases hti0 : 0 < ti
        · exact ih (p.drop 1) (by rw [p.drop_length, hpEq]; omega)
            _ (getVert_mem_drop_one_support p hti0 hti)
            _ (getVert_mem_drop_one_support p (by omega) htj) hzij
        · obtain rfl : ti = 0 := by omega
          by_cases htjL : tj < p.length
          · exact ih (p.take T) (p.take_length T ▸ Nat.min_le_left _ _)
              _ (getVert_mem_take_support p (by omega) hti)
              _ (getVert_mem_take_support p (by omega) htjL.le) hzij
          · obtain rfl : tj = p.length := by omega
            rw [p.getVert_zero, p.getVert_length] at hzij ⊢
            exact eq_zstar_endpoints_of_walk hω hg hdiff hgap hωρ ih p hpEq hzij

/-- Whenever `g ∈ ModulusClass X Y (fun t ↦ 2 * ω t)` satisfies
`g (x i) = μstar (zstar i) - μhat (zhat i)` on a `ρ`-connected point cloud with
`2 * ω ρ < γ / M` and minimum level separation `γ`, `zhat` refines `zstar`. -/
theorem eq_zstar_of_eq_zhat {n M : ℕ} {x : Fin n → X} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {g : X → Y} (hg : g ∈ ModulusClass X Y (fun t ↦ 2 * ω t))
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hdiff : ∀ i : Fin n, g (x i) = μstar (zstar i) - μhat (zhat i))
    {γ ρ : ℝ} (hgap : ∀ k ℓ : Fin M, k ≠ ℓ → γ ≤ ‖μstar k - μstar ℓ‖)
    (hconn : (neighborGraph x ρ).Connected) (hωρ : 2 * ω ρ < γ / M) :
    ∀ i j : Fin n, zhat i = zhat j → zstar i = zstar j := fun i j hzij ↦ by
  obtain ⟨p⟩ := hconn i j
  exact eq_zstar_of_walk_length_le hω hg hdiff hgap hωρ p.length p le_rfl
    i p.start_mem_support j p.end_mem_support hzij

/-- Under the hypotheses of `eq_zstar_of_eq_zhat` together with surjectivity of `zstar`, there
exists a label permutation `σ` aligning `zhat` to `zstar` with zero empirical classification
error rate. -/
theorem zeroMisclassificationUpToPerm_of_connected {n M : ℕ} [NeZero n] {x : Fin n → X}
    {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {g : X → Y}
    (hg : g ∈ ModulusClass X Y (fun t ↦ 2 * ω t))
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hdiff : ∀ i : Fin n, g (x i) = μstar (zstar i) - μhat (zhat i))
    (hz : Function.Surjective zstar)
    {γ ρ : ℝ} (hgap : ∀ k ℓ : Fin M, k ≠ ℓ → γ ≤ ‖μstar k - μstar ℓ‖)
    (hconn : (neighborGraph x ρ).Connected) (hωρ : 2 * ω ρ < γ / M) :
    ∃ σ : Equiv.Perm (Fin M),
      (∀ i : Fin n, σ (zhat i) = zstar i) ∧
        ProbabilityTheory.classificationErrorRate Finset.univ (σ ∘ zhat) zstar = 0 := by
  obtain ⟨σ, hσ⟩ := (zeroMisclassificationUpToPerm_iff zhat zstar).mp
    (zeroMisclassificationUpToPerm_of_refinement hz
      (eq_zstar_of_eq_zhat hω hg hdiff hgap hconn hωρ))
  exact ⟨σ, hσ, (ProbabilityTheory.classificationErrorRate_eq_zero_iff
    Finset.univ_nonempty (σ ∘ zhat) zstar).mpr fun i _ ↦ hσ i⟩

end

end PathShortcutAndMisclassification

section ClusterAndLevelRecovery

/-- In the single-cluster degenerate case `M = 1`, any estimated labeling has zero
misclassification error relative to `zstar`. -/
theorem clusterRecovery_fin_one {n : ℕ} (zhat zstar : Fin n → Fin 1) :
    ZeroMisclassificationUpToPerm zhat zstar :=
  (zeroMisclassificationUpToPerm_iff ..).mpr ⟨Equiv.refl (Fin 1), fun _ ↦ Subsingleton.elim _ _⟩

section
variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]

private lemma zeroMisclassificationUpToPerm_of_pointCloud_fit {n M : ℕ} [NeZero n] (hM : 2 ≤ M)
    {x : Fin n → X} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fstar fhat : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    (hfhat : fhat ∈ ModulusClass X Y ω)
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hfit : ∀ i : Fin n, fhat (x i) + μhat (zhat i) = fstar (x i) + μstar (zstar i))
    (hz : Function.Surjective zstar)
    (hconn : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M)) :
    ZeroMisclassificationUpToPerm zhat zstar := by
  have hdiff : ∀ i : Fin n, fhat (x i) - fstar (x i) = μstar (zstar i) - μhat (zhat i) :=
    fun i ↦ by rw [sub_eq_sub_iff_add_eq_add, add_comm (μstar (zstar i)), ← hfit i, add_comm]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hM
  have hωρ : 2 * ω (pointCloudConnectivity x) < minLevelGap μstar / M :=
    (by linarith : 2 * ω (pointCloudConnectivity x) < 2 * (minLevelGap μstar / (2 * M))).trans_eq
      (by field_simp [hMpos.ne'])
  exact zeroMisclassificationUpToPerm_of_refinement hz
    (eq_zstar_of_eq_zhat hω (sub_mem_modulusClass_two_mul hfhat hfstar) hdiff
      (fun _ _ hkl ↦ minLevelGap_le μstar hkl) (connected_neighborGraph_connectivity x) hωρ)

/-- Cluster recovery for unconstrained global optimization solutions under
`ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M)` and surjectivity of `zstar`. -/
theorem clusterRecovery_of_isRecoverySolution {n M : ℕ} [NeZero n] (hM : 2 ≤ M)
    {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    (hz : Function.Surjective zstar)
    (hconn : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsRecoverySolution x y ω fhat μhat zhat) :
    ZeroMisclassificationUpToPerm zhat zstar :=
  zeroMisclassificationUpToPerm_of_pointCloud_fit hM hω hfstar
    ((isRecoverySolution_iff ..).mp hsol).1 (eq_of_isRecoverySolution hfstar hmodel hsol) hz hconn

/-- Cluster recovery for prescribed-mean optimization solutions under
`ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M)` and surjectivity of `zstar`. -/
theorem clusterRecovery_of_isMeanRecoverySolution [Module ℝ Y] {n M : ℕ} [NeZero n]
    (hM : 2 ≤ M) {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fbar : Y} {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    (hz : Function.Surjective zstar)
    (hconn : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsMeanRecoverySolution x y ω fbar fhat μhat zhat) :
    ZeroMisclassificationUpToPerm zhat zstar :=
  zeroMisclassificationUpToPerm_of_pointCloud_fit hM hω hfstar
    ((isMeanRecoverySolution_iff ..).mp hsol).1
    (eq_of_isMeanRecoverySolution hfstar hmodel hsol) hz hconn

private lemma norm_cluster_diff_le_walk {n M : ℕ} {x : Fin n → X} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) {g : X → Y}
    (hg : g ∈ ModulusClass X Y (fun t ↦ 2 * ω t))
    {zstar : Fin n → Fin M} (hz : Function.Surjective zstar)
    {Δ : Fin M → Y} (hgΔ : ∀ i : Fin n, g (x i) = Δ (zstar i)) {δ : ℝ} :
    ∀ {k ℓ : Fin M} (p : (clusterGraph x zstar δ).Walk k ℓ),
      ‖Δ k - Δ ℓ‖ ≤ (p.length : ℝ) * (2 * ω δ) := by
  intro k ℓ p; induction p with
  | nil => simp
  | @cons a c b hadj q ih =>
    obtain ⟨i, hi, j, hj, hdist⟩ := exists_mem_clusterSet_dist_eq_clusterDist (x := x)
      (clusterSet_nonempty_of_surjective hz a) (clusterSet_nonempty_of_surjective hz c)
    rw [mem_clusterSet_iff] at hi hj
    have hac : ‖Δ a - Δ c‖ ≤ 2 * ω δ := by
      rw [← hi, ← hj, ← hgΔ i, ← hgΔ j]
      exact ((mem_modulusClass_iff.mp hg) _ _).trans (mul_le_mul_of_nonneg_left
        (hω.mono dist_nonneg (hdist.le.trans (clusterGraph_adj.mp hadj).2)) (by norm_num))
    calc ‖Δ a - Δ b‖ = ‖(Δ a - Δ c) + (Δ c - Δ b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Δ a - Δ c‖ + ‖Δ c - Δ b‖ := norm_add_le _ _
      _ ≤ 2 * ω δ + (q.length : ℝ) * (2 * ω δ) := add_le_add hac ih
      _ = (((q.cons hadj).length : ℕ) : ℝ) * (2 * ω δ) := by
          rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

section
variable [NormedSpace ℝ Y]

private lemma level_dev_bound_of_aligned_fit {n M : ℕ} [NeZero n] [NeZero M]
    {x : Fin n → X} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fbar : Y} {fstar fhat : X → Y}
    (hfstar : fstar ∈ ModulusClass X Y ω) (hfhat : fhat ∈ ModulusClass X Y ω)
    (hmean : (n : ℝ)⁻¹ • ∑ i : Fin n, fhat (x i) = fbar)
    {μstar μhat : Fin M → Y} {zstar zhat : Fin n → Fin M}
    (hz : Function.Surjective zstar) {σ : Equiv.Perm (Fin M)}
    (hσ : ∀ i : Fin n, σ (zhat i) = zstar i)
    (hfit : ∀ i : Fin n, fhat (x i) + μhat (zhat i) = fstar (x i) + μstar (zstar i)) :
    ∀ k : Fin M, ‖μstar k - μhat (σ.symm k)‖ ≤
      2 * (M - 1 : ℝ) * ω (labelDistance x zstar) +
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i) - fbar‖ := by
  let g : X → Y := fun u ↦ fhat u - fstar u
  let Δ : Fin M → Y := fun k ↦ μstar k - μhat (σ.symm k)
  have hgΔ : ∀ i : Fin n, g (x i) = Δ (zstar i) := fun i ↦ by
    have hzi : σ.symm (zstar i) = zhat i := by rw [← hσ i, σ.symm_apply_apply]
    dsimp [g, Δ]
    rw [hzi, sub_eq_sub_iff_add_eq_add, add_comm (μstar (zstar i)), ← hfit i, add_comm]
  have hpair : ∀ k ℓ : Fin M, ‖Δ k - Δ ℓ‖ ≤ 2 * (M - 1 : ℝ) * ω (labelDistance x zstar) := by
    intro k ℓ
    obtain ⟨p, hp⟩ := (connected_clusterGraph_labelDistance x zstar).exists_isPath k ℓ
    have hcast : (p.length : ℝ) ≤ (M : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne M))]
      exact Nat.cast_le.mpr (Nat.le_pred_of_lt (by simpa [Fintype.card_fin] using hp.length_lt))
    have hwalk := norm_cluster_diff_le_walk hω
      (sub_mem_modulusClass_two_mul hfhat hfstar) hz hgΔ p
    exact hwalk.trans ((mul_le_mul_of_nonneg_right hcast (mul_nonneg (by norm_num)
      (hω.nonneg (labelDistance_nonneg x zstar)))).trans_eq (by ring))
  let π : Fin M → ℝ := fun ℓ ↦ ((clusterSet zstar ℓ).card : ℝ) / (n : ℝ)
  have hπ_nn : ∀ ℓ : Fin M, 0 ≤ π ℓ := fun _ ↦ by positivity
  have hpart := isClusterPartition_clusterSet zstar
  have hπ_sum : ∑ ℓ : Fin M, π ℓ = 1 := by
    have hcard : ∑ ℓ : Fin M, (clusterSet zstar ℓ).card = n := by
      simpa [Finset.card_fin] using hpart.card_sum
    rw [← Finset.sum_div, ← Nat.cast_sum, hcard, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  have havg_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i) = ∑ ℓ : Fin M, π ℓ • Δ ℓ := by
    have hsum : ∑ i : Fin n, g (x i) = ∑ ℓ : Fin M, (clusterSet zstar ℓ).card • Δ ℓ := by
      rw [hpart.sum_biUnion (fun i ↦ g (x i))]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hgΔ i, mem_clusterSet_iff.mp hi]),
          Finset.sum_const]
    rw [hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_eq_div]
  have havg_diff : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g (x i)‖ =
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i) - fbar‖ := by
    dsimp only [g]; rw [Finset.sum_sub_distrib, smul_sub, hmean, norm_sub_rev]
  intro k
  have hΔ_sub : Δ k - (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i) = ∑ ℓ : Fin M, π ℓ • (Δ k - Δ ℓ) := by
    rw [havg_eq]
    calc Δ k - ∑ ℓ : Fin M, π ℓ • Δ ℓ
        = ∑ ℓ : Fin M, π ℓ • Δ k - ∑ ℓ : Fin M, π ℓ • Δ ℓ := by
          rw [← Finset.sum_smul, hπ_sum, one_smul]
      _ = ∑ ℓ : Fin M, (π ℓ • Δ k - π ℓ • Δ ℓ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ ℓ : Fin M, π ℓ • (Δ k - Δ ℓ) :=
          Finset.sum_congr rfl fun ℓ _ ↦ (smul_sub ..).symm
  have hdev : ‖Δ k - (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i)‖ ≤
      2 * (M - 1 : ℝ) * ω (labelDistance x zstar) := by
    rw [hΔ_sub]; refine (norm_sum_le _ _).trans ?_
    calc ∑ ℓ : Fin M, ‖π ℓ • (Δ k - Δ ℓ)‖
        = ∑ ℓ : Fin M, π ℓ * ‖Δ k - Δ ℓ‖ :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hπ_nn ℓ)]
      _ ≤ ∑ ℓ : Fin M, π ℓ * (2 * (M - 1 : ℝ) * ω (labelDistance x zstar)) :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hpair k ℓ) (hπ_nn ℓ)
      _ = 2 * (M - 1 : ℝ) * ω (labelDistance x zstar) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
  calc ‖Δ k‖ = ‖(Δ k - (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i)) + (n : ℝ)⁻¹ • ∑ i : Fin n, g (x i)‖ :=
        by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdev havg_diff.le)

/-- Level recovery bound for prescribed-mean recovery solutions: after aligning recovered cluster
labels by an optimal permutation `σ`, each level error is bounded by
`2 * (M - 1) * ω (labelDistance x zstar)` plus the empirical mean discrepancy. -/
theorem levelRecovery_of_isMeanRecoverySolution {n M : ℕ} [NeZero n] (hM : 2 ≤ M)
    {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fbar : Y} {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    (hz : Function.Surjective zstar)
    (hconn : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsMeanRecoverySolution x y ω fbar fhat μhat zhat) :
    ∃ σ : Equiv.Perm (Fin M),
      (∀ i : Fin n, σ (zhat i) = zstar i) ∧
        ∀ k : Fin M, ‖μstar k - μhat (σ.symm k)‖ ≤
          2 * (M - 1 : ℝ) * ω (labelDistance x zstar) +
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i) - fbar‖ := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := (zeroMisclassificationUpToPerm_iff zhat zstar).mp
    (clusterRecovery_of_isMeanRecoverySolution hM hω hfstar hmodel hz hconn hsol)
  have hsol' := (isMeanRecoverySolution_iff ..).mp hsol
  exact ⟨σ, hσ, level_dev_bound_of_aligned_fit hω hfstar hsol'.1 hsol'.2.1 hz hσ
    (eq_of_isMeanRecoverySolution hfstar hmodel hsol)⟩

/-- Level recovery bound for zero-mean recovery solutions (`fbar = 0`). -/
theorem levelRecovery_of_isZeroMeanRecoverySolution {n M : ℕ} [NeZero n] (hM : 2 ≤ M)
    {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    (hz : Function.Surjective zstar)
    (hconn : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * M))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsZeroMeanRecoverySolution x y ω fhat μhat zhat) :
    ∃ σ : Equiv.Perm (Fin M),
      (∀ i : Fin n, σ (zhat i) = zstar i) ∧
        ∀ k : Fin M, ‖μstar k - μhat (σ.symm k)‖ ≤
          2 * (M - 1 : ℝ) * ω (labelDistance x zstar) +
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i)‖ := by
  rw [isZeroMeanRecoverySolution_iff] at hsol
  simpa only [sub_zero] using
    levelRecovery_of_isMeanRecoverySolution hM hω hfstar hmodel hz hconn hsol

end
end

end ClusterAndLevelRecovery

section AsymptoticIdentifiability

private lemma two_le_of_pos_minLevelGap {Y : Type*} [NormedAddCommGroup Y] {M : ℕ}
    {μ : Fin M → Y} (hgap : 0 < minLevelGap μ) : 2 ≤ M := by
  by_contra hlt
  have : Subsingleton (Fin M) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hzero : minLevelGap μ = 0 := by
    rw [minLevelGap_def]; split_ifs with h
    · obtain ⟨⟨a, b⟩, hp⟩ := h; exact absurd (Subsingleton.elim a b) (Finset.mem_filter.mp hp).2
    · rfl
  linarith

section
variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {N M : ℕ → ℕ} {x : ∀ n, Fin (N n) → X} {y : ∀ n, Fin (N n) → Y}
  {μstar : ∀ n, Fin (M n) → Y} {zstar : ∀ n, Fin (N n) → Fin (M n)}
  {fhat : ℕ → X → Y} {μhat : ∀ n, Fin (M n) → Y} {zhat : ∀ n, Fin (N n) → Fin (M n)}

/-- Asymptotic identifiability: along any sequence of point clouds with eventually satisfied
connectivity and surjectivity hypotheses, if `M_n * ω(δ_lbl^(n)) → 0` and the empirical mean of
`fstar` tends to `0`, then zero-mean recovery solutions recover true labels eventually and true
levels uniformly up to label permutations. -/
theorem asymptoticIdentifiability {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    (hmodel : ∀ᶠ n in atTop, ∀ i : Fin (N n), y n i = fstar (x n i) + μstar n (zstar n i))
    (hz : ∀ᶠ n in atTop, Function.Surjective (zstar n))
    (hconn : ∀ᶠ n in atTop, ω (pointCloudConnectivity (x n)) < minLevelGap (μstar n) / (2 * M n))
    (hsol : ∀ᶠ n in atTop, IsZeroMeanRecoverySolution (x n) (y n) ω (fhat n) (μhat n) (zhat n))
    (hω_lim : Tendsto (fun n ↦ (M n : ℝ) * ω (labelDistance (x n) (zstar n))) atTop (𝓝 0))
    (hf_lim : Tendsto (fun n ↦ (N n : ℝ)⁻¹ • ∑ i : Fin (N n), fstar (x n i)) atTop (𝓝 0)) :
    ∃ σ : ∀ n, Equiv.Perm (Fin (M n)),
      (∀ᶠ n in atTop, ∀ i : Fin (N n), σ n (zhat n i) = zstar n i) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖ < ε) ∧
      Tendsto (fun n ↦ ⨆ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖) atTop (𝓝 0) := by
  classical
  have hM : ∀ᶠ n in atTop, 2 ≤ M n := hconn.mono fun n hn ↦ by
    have hpos : 0 < minLevelGap (μstar n) / (2 * M n) :=
      (hω.nonneg (pointCloudConnectivity_nonneg (x n))).trans_lt hn
    refine two_le_of_pos_minLevelGap (μ := μstar n) ?_
    by_contra hle; push Not at hle
    exact absurd (div_nonpos_of_nonpos_of_nonneg hle (by positivity)) hpos.not_ge
  let P (n : ℕ) (σn : Equiv.Perm (Fin (M n))) : Prop :=
    (∀ i : Fin (N n), σn (zhat n i) = zstar n i) ∧
    ∀ k : Fin (M n), ‖μstar n k - μhat n (σn.symm k)‖ ≤
      2 * (M n - 1 : ℝ) * ω (labelDistance (x n) (zstar n)) +
        ‖(N n : ℝ)⁻¹ • ∑ i : Fin (N n), fstar (x n i)‖
  have hev : ∀ᶠ n in atTop, ∃ σn : Equiv.Perm (Fin (M n)), P n σn := by
    filter_upwards [hM, hmodel, hz, hconn, hsol] with n hMn hmodn hzn hcn hsn
    obtain ⟨i, _⟩ := hzn ⟨0, by omega⟩
    have : NeZero (N n) := ⟨Nat.ne_zero_of_lt i.pos⟩
    exact levelRecovery_of_isZeroMeanRecoverySolution hMn hω hfstar hmodn hzn hcn hsn
  let σ : ∀ n, Equiv.Perm (Fin (M n)) := fun n ↦
    if h : ∃ σn, P n σn then Classical.choose h else Equiv.refl _
  have hσ_ev : ∀ᶠ n in atTop, P n (σ n) :=
    hev.mono fun n hn ↦ by dsimp only [σ]; split_ifs; exact Classical.choose_spec hn
  let B : ℕ → ℝ := fun n ↦ 2 * ((M n : ℝ) * ω (labelDistance (x n) (zstar n))) +
    ‖(N n : ℝ)⁻¹ • ∑ i : Fin (N n), fstar (x n i)‖
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B, mul_zero, add_zero] using
      (hω_lim.const_mul 2).add (tendsto_zero_iff_norm_tendsto_zero.mp hf_lim)
  have hbound_B : ∀ᶠ n in atTop, ∀ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖ ≤ B n := by
    filter_upwards [hσ_ev] with n hσn k
    have hω_nn := hω.nonneg (labelDistance_nonneg (x n) (zstar n))
    have hM_le : (M n - 1 : ℝ) ≤ (M n : ℝ) := by linarith
    exact (hσn.2 k).trans (by dsimp only [B]; nlinarith)
  have hsup_le : ∀ᶠ n in atTop,
      0 ≤ ⨆ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖ ∧
      (⨆ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖) ≤ B n := by
    filter_upwards [hM, hbound_B] with n hMn hBn
    have : Nonempty (Fin (M n)) := ⟨⟨0, by omega⟩⟩
    exact ⟨le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) ⟨0, by omega⟩
      (norm_nonneg _), ciSup_le hBn⟩
  refine ⟨σ, hσ_ev.mono fun _ h ↦ h.1, fun ε hε ↦ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
      (hsup_le.mono fun _ h ↦ h.1) (hsup_le.mono fun _ h ↦ h.2)⟩
  filter_upwards [hbound_B, (tendsto_order.mp hB_lim).2 ε hε] with n hBn hBlt k
  exact (hBn k).trans_lt hBlt

/-- Bounded-`M_n` sufficient condition for asymptotic identifiability: if `M_n` is eventually
bounded above, `minLevelGap` is eventually bounded below by `c > 0`, `ω` vanishes and is
right-continuous at `0`, and `ρ_min`, `δ_lbl`, and the empirical mean of `fstar` tend to `0`, then
asymptotic identifiability holds. -/
theorem asymptoticIdentifiability_of_bounded_numClasses {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) (hω0 : ω 0 = 0) (hωc : ContinuousWithinAt ω (Set.Ici 0) 0)
    {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y ω)
    (hmodel : ∀ᶠ n in atTop, ∀ i : Fin (N n), y n i = fstar (x n i) + μstar n (zstar n i))
    (hz : ∀ᶠ n in atTop, Function.Surjective (zstar n))
    (hM_bdd : ∃ Mmax : ℕ, ∀ᶠ n in atTop, M n ≤ Mmax)
    (hΔ : ∃ c > 0, ∀ᶠ n in atTop, c ≤ minLevelGap (μstar n))
    (hρ_lim : Tendsto (fun n ↦ pointCloudConnectivity (x n)) atTop (𝓝 0))
    (hδ_lim : Tendsto (fun n ↦ labelDistance (x n) (zstar n)) atTop (𝓝 0))
    (hf_lim : Tendsto (fun n ↦ (N n : ℝ)⁻¹ • ∑ i : Fin (N n), fstar (x n i)) atTop (𝓝 0))
    (hsol : ∀ᶠ n in atTop, IsZeroMeanRecoverySolution (x n) (y n) ω (fhat n) (μhat n) (zhat n)) :
    ∃ σ : ∀ n, Equiv.Perm (Fin (M n)),
      (∀ᶠ n in atTop, ∀ i : Fin (N n), σ n (zhat n i) = zstar n i) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖ < ε) ∧
      Tendsto (fun n ↦ ⨆ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖) atTop (𝓝 0) := by
  obtain ⟨Mmax, hMmax⟩ := hM_bdd; obtain ⟨c, hcpos, hΔev⟩ := hΔ
  have hM : ∀ᶠ n in atTop, 2 ≤ M n :=
    hΔev.mono fun _ hn ↦ two_le_of_pos_minLevelGap (hcpos.trans_le hn)
  have hcomp : ∀ {u : ℕ → ℝ}, (∀ n, 0 ≤ u n) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n ↦ ω (u n)) atTop (𝓝 0) := fun hu h ↦ hω0 ▸ hωc.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h (Eventually.of_forall hu))
  let Mpos := max Mmax 1
  have hconn : ∀ᶠ n in atTop,
      ω (pointCloudConnectivity (x n)) < minLevelGap (μstar n) / (2 * M n) := by
    have hωρ := hcomp (fun n ↦ pointCloudConnectivity_nonneg (x n)) hρ_lim
    filter_upwards [(tendsto_order.mp hωρ).2 _ (by positivity : 0 < c / (2 * (Mpos : ℝ))),
      hM, hMmax, hΔev] with n hωn hMn hMle hΔn
    have hMn_pos : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hMn
    have hM_le_pos : (M n : ℝ) ≤ (Mpos : ℝ) := by exact_mod_cast hMle.trans (le_max_left _ _)
    exact hωn.trans_le ((div_le_div_of_nonneg_right hΔn (by positivity)).trans
      (div_le_div_of_nonneg_left (hcpos.le.trans hΔn) (by positivity) (by gcongr)))
  have hω_lim : Tendsto (fun n ↦ (M n : ℝ) * ω (labelDistance (x n) (zstar n))) atTop (𝓝 0) := by
    have hωδ := hcomp (fun n ↦ labelDistance_nonneg (x n) (zstar n)) hδ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hωδ.const_mul (Mmax : ℝ))
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (hω.nonneg (labelDistance_nonneg (x n) (zstar n)))) ?_
    filter_upwards [hMmax] with n hMle
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hMle)
      (hω.nonneg (labelDistance_nonneg (x n) (zstar n)))
  exact asymptoticIdentifiability hω hfstar hmodel hz hconn hsol hω_lim hf_lim

/-- Lipschitz sufficient condition for unbounded `M_n`: if `fstar` has modulus `ω(t) = L * t`
with `0 ≤ L`, `0 < minLevelGap (μstar n)` eventually, `M_n * ρ_min^(n) / Δ_n → 0`,
`M_n * δ_lbl^(n) → 0`, and the empirical mean of `fstar` tends to `0`, then asymptotic
identifiability holds. -/
theorem asymptoticIdentifiability_of_lipschitz {L : ℝ} (hL : 0 ≤ L)
    {fstar : X → Y} (hfstar : fstar ∈ ModulusClass X Y (fun t ↦ L * t))
    (hmodel : ∀ᶠ n in atTop, ∀ i : Fin (N n), y n i = fstar (x n i) + μstar n (zstar n i))
    (hz : ∀ᶠ n in atTop, Function.Surjective (zstar n))
    (hΔ : ∀ᶠ n in atTop, 0 < minLevelGap (μstar n))
    (hρ_lim : Tendsto
      (fun n ↦ (M n : ℝ) * pointCloudConnectivity (x n) / minLevelGap (μstar n)) atTop (𝓝 0))
    (hδ_lim : Tendsto (fun n ↦ (M n : ℝ) * labelDistance (x n) (zstar n)) atTop (𝓝 0))
    (hf_lim : Tendsto (fun n ↦ (N n : ℝ)⁻¹ • ∑ i : Fin (N n), fstar (x n i)) atTop (𝓝 0))
    (hsol : ∀ᶠ n in atTop,
      IsZeroMeanRecoverySolution (x n) (y n) (fun t ↦ L * t) (fhat n) (μhat n) (zhat n)) :
    ∃ σ : ∀ n, Equiv.Perm (Fin (M n)),
      (∀ᶠ n in atTop, ∀ i : Fin (N n), σ n (zhat n i) = zstar n i) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖ < ε) ∧
      Tendsto (fun n ↦ ⨆ k : Fin (M n), ‖μstar n k - μhat n ((σ n).symm k)‖) atTop (𝓝 0) := by
  have hM : ∀ᶠ n in atTop, 2 ≤ M n := hΔ.mono fun _ hn ↦ two_le_of_pos_minLevelGap hn
  have hconn : ∀ᶠ n in atTop,
      L * pointCloudConnectivity (x n) < minLevelGap (μstar n) / (2 * M n) := by
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · filter_upwards [hM, hΔ] with n hMn hΔn
      have : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hMn
      rw [zero_mul]; positivity
    · filter_upwards [(tendsto_order.mp hρ_lim).2 _ (by positivity : 0 < 1 / (2 * L)), hM, hΔ]
        with n hρn hMn hΔn
      have : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hMn
      rw [div_lt_iff₀ hΔn] at hρn
      have h1 : 2 * L * ((M n : ℝ) * pointCloudConnectivity (x n)) < minLevelGap (μstar n) :=
        (mul_lt_mul_of_pos_left hρn (by positivity)).trans_eq (by field_simp [hLpos.ne'])
      rw [lt_div_iff₀ (by positivity)]; linarith
  exact asymptoticIdentifiability (isModulusOfContinuity_mul hL) hfstar hmodel hz hconn hsol
    (by simpa only [mul_zero, mul_left_comm] using hδ_lim.const_mul L) hf_lim

end

end AsymptoticIdentifiability

section NonVacuityAndErrata

private lemma minLevelGap_ge_of_forall {Y : Type*} [NormedAddCommGroup Y] {M : ℕ}
    (hM : 2 ≤ M) (μ : Fin M → Y) {c : ℝ}
    (hc : ∀ k ℓ : Fin M, k ≠ ℓ → c ≤ ‖μ k - μ ℓ‖) : c ≤ minLevelGap μ := by
  have hne : (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  rw [minLevelGap_def]; split_ifs
  exact Finset.le_inf' _ _ fun p hp ↦ hc p.1 p.2 (Finset.mem_filter.mp hp).2

private lemma pointCloudConnectivity_le_of_fin_succ {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → dist (x ⟨k, by omega⟩) (x ⟨k + 1, hk⟩) ≤ ρ) :
    pointCloudConnectivity x ≤ ρ := by
  refine pointCloudConnectivity_le_of_connected hρ
    { preconnected := fun i j ↦ ?_, nonempty := ⟨0⟩ }
  have hreach : ∀ k : ℕ, (hk : k < n) → (neighborGraph x ρ).Reachable 0 ⟨k, hk⟩ := fun k hk ↦ by
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih => exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (neighborGraph_adj.mpr ⟨by simp [Fin.ext_iff], hstep k hk⟩))
  exact (hreach i.1 i.2).symm.trans (hreach j.1 j.2)

private lemma pointCloudConnectivity_fin_two_le_one : pointCloudConnectivity ![0, (1 : ℝ)] ≤ 1 :=
  pointCloudConnectivity_le_of_fin_succ ![0, 1] 1 (by norm_num) fun k hk ↦ match k with
    | 0 => by simp [Real.dist_eq]
    | _ + 1 => by omega

private lemma isRecoverySolution_of_fit {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {n M : ℕ} {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ}
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M} (hfhat : fhat ∈ ModulusClass X Y ω)
    (hfit : ∀ i : Fin n, y i = fhat (x i) + μhat (zhat i)) :
    IsRecoverySolution x y ω fhat μhat zhat :=
  (isRecoverySolution_iff ..).mpr ⟨hfhat, fun f μ z _ ↦ by
    rw [recoveryObj_eq_zero_of_model x y fhat μhat zhat hfit]; exact recoveryObj_nonneg x y f μ z⟩

private lemma isZeroMeanRecoverySolution_of_fit {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] [Module ℝ Y] {n M : ℕ} {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ}
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M} (hfhat : fhat ∈ ModulusClass X Y ω)
    (hmean : (n : ℝ)⁻¹ • ∑ i : Fin n, fhat (x i) = 0)
    (hfit : ∀ i : Fin n, y i = fhat (x i) + μhat (zhat i)) :
    IsZeroMeanRecoverySolution x y ω fhat μhat zhat :=
  (isZeroMeanRecoverySolution_iff ..).mpr ((isMeanRecoverySolution_iff ..).mpr ⟨hfhat, hmean,
    fun f μ z _ _ ↦ by
      rw [recoveryObj_eq_zero_of_model x y fhat μhat zhat hfit]
      exact recoveryObj_nonneg x y f μ z⟩)

private lemma isModulusOfContinuity_id : IsModulusOfContinuity id :=
  (isModulusOfContinuity_iff id).mpr ⟨fun _ ht ↦ ht, fun _ _ _ _ hst ↦ hst⟩

private lemma zero_mem_modulusClass_id : (fun _ : ℝ ↦ (0 : ℝ)) ∈ ModulusClass ℝ ℝ id :=
  mem_modulusClass_iff.mpr fun _ _ ↦ by simp

/-- Non-degenerate `M = 3`, `n = 4` non-constant smooth witness satisfying every hypothesis of
cluster and level recovery with a non-identity label permutation `zhat ≠ zstar`. -/
theorem exists_nondegenerate_recovery_witness :
    ∃ (x : Fin 4 → ℝ) (y : Fin 4 → ℝ) (ω : ℝ → ℝ) (fstar fhat : ℝ → ℝ)
      (μstar μhat : Fin 3 → ℝ) (zstar zhat : Fin 4 → Fin 3),
      ContDiff ℝ (⊤ : ℕ∞) fstar ∧ (∃ a b : ℝ, fstar a ≠ fstar b) ∧
        IsModulusOfContinuity ω ∧ fstar ∈ ModulusClass ℝ ℝ ω ∧
        (∀ i : Fin 4, y i = fstar (x i) + μstar (zstar i)) ∧ Function.Surjective zstar ∧
        ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * (3 : ℕ)) ∧
        IsRecoverySolution x y ω fhat μhat zhat ∧
        IsZeroMeanRecoverySolution x y ω fhat μhat zhat ∧ zhat ≠ zstar := by
  let x : Fin 4 → ℝ := ![-1, -(1 / 2 : ℝ), 1 / 2, 1]
  let ω : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * t
  let fstar : ℝ → ℝ := fun u ↦ (1 / 10 : ℝ) * Real.sin u
  let μstar : Fin 3 → ℝ := ![0, 1, 2]; let zstar : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let y : Fin 4 → ℝ := fun i ↦ fstar (x i) + μstar (zstar i)
  let μhat : Fin 3 → ℝ := ![2, 1, 0]; let zhat : Fin 4 → Fin 3 := ![2, 1, 1, 0]
  have hω : IsModulusOfContinuity ω := isModulusOfContinuity_mul (by norm_num)
  have hfstar : fstar ∈ ModulusClass ℝ ℝ ω := mem_modulusClass_iff.mpr fun u v ↦ by
    rw [Real.norm_eq_abs, Real.dist_eq, show (1 / 10 : ℝ) * Real.sin u -
      (1 / 10 : ℝ) * Real.sin v = (1 / 10 : ℝ) * (Real.sin u - Real.sin v) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (by norm_num)
  have hρ_le := pointCloudConnectivity_le_of_fin_succ x 1 (by norm_num) fun k hk ↦ match k with
    | 0 | 1 | 2 => by simp [x, Real.dist_eq]; norm_num
    | _ + 3 => by omega
  have hgap : (1 : ℝ) ≤ minLevelGap μstar :=
    minLevelGap_ge_of_forall (by decide) μstar fun k ℓ hne ↦ by
      fin_cases k <;> fin_cases ℓ <;>
        first | exact absurd rfl hne | (simp [μstar]; done) | (simp [μstar]; norm_num)
  have hω_bnd : ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * (3 : ℕ)) := by
    have h1 : ω (pointCloudConnectivity x) ≤ 1 / 10 :=
      (hω.mono (pointCloudConnectivity_nonneg x) hρ_le).trans_eq (by simp [ω])
    have h2 : (1 : ℝ) / 6 ≤ minLevelGap μstar / (2 * (3 : ℕ)) := by norm_num; linarith
    linarith
  have hfit : ∀ i : Fin 4, y i = fstar (x i) + μhat (zhat i) := fun i ↦ by
    fin_cases i <;> simp [y, μhat, zhat, μstar, zstar]
  have hmean : (4 : ℝ)⁻¹ • ∑ i : Fin 4, fstar (x i) = 0 := by
    have hsum : ∑ i : Fin 4, fstar (x i) = 0 := by
      rw [Fin.sum_univ_four]
      simp only [fstar, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.sin_neg]; ring
    rw [hsum, smul_zero]
  refine ⟨x, y, ω, fstar, fstar, μstar, μhat, zstar, zhat, contDiff_const.mul Real.contDiff_sin,
    ⟨0, Real.pi / 2, by simp [fstar]⟩, hω, hfstar, fun _ ↦ rfl,
    fun k ↦ by fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩], hω_bnd,
    isRecoverySolution_of_fit hfstar hfit, isZeroMeanRecoverySolution_of_fit hfstar hmean hfit,
    fun h ↦ by have := congrFun h 0; simp [zhat, zstar] at this⟩

/-- Errata counterexample showing cluster recovery fails when surjectivity of `zstar` is
omitted (`M = 3`, `n = 2`, `zstar = ![0, 0]`, `zhat = ![0, 1]`). -/
theorem exists_counterexample_clusterRecovery_without_surjective :
    ∃ (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ω : ℝ → ℝ) (fstar fhat : ℝ → ℝ)
      (μstar μhat : Fin 3 → ℝ) (zstar zhat : Fin 2 → Fin 3),
      IsModulusOfContinuity ω ∧ fstar ∈ ModulusClass ℝ ℝ ω ∧
        (∀ i : Fin 2, y i = fstar (x i) + μstar (zstar i)) ∧
        ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * (3 : ℕ)) ∧
        IsRecoverySolution x y ω fhat μhat zhat ∧
        IsZeroMeanRecoverySolution x y ω fhat μhat zhat ∧
        ¬ ZeroMisclassificationUpToPerm zhat zstar := by
  let x : Fin 2 → ℝ := ![0, 1]; let f0 : ℝ → ℝ := fun _ ↦ 0
  let μstar : Fin 3 → ℝ := ![0, 100, 200]; let zstar : Fin 2 → Fin 3 := ![0, 0]
  let y : Fin 2 → ℝ := ![0, 0]; let μhat : Fin 3 → ℝ := ![0, 0, 0]
  let zhat : Fin 2 → Fin 3 := ![0, 1]
  have hgap : (100 : ℝ) ≤ minLevelGap μstar :=
    minLevelGap_ge_of_forall (by decide) μstar fun k ℓ hne ↦ by
      fin_cases k <;> fin_cases ℓ <;>
        first | exact absurd rfl hne | (simp [μstar]; done) | (simp [μstar]; norm_num)
  have hω_bnd : id (pointCloudConnectivity x) < minLevelGap μstar / (2 * (3 : ℕ)) := by
    have := pointCloudConnectivity_fin_two_le_one; dsimp only [id]; linarith
  have hfit : ∀ i : Fin 2, y i = f0 (x i) + μhat (zhat i) := fun i ↦ by
    fin_cases i <;> simp [y, f0, μhat, zhat]
  refine ⟨x, y, id, f0, f0, μstar, μhat, zstar, zhat, isModulusOfContinuity_id,
    zero_mem_modulusClass_id, fun i ↦ by fin_cases i <;> simp [y, f0, μstar, zstar], hω_bnd,
    isRecoverySolution_of_fit zero_mem_modulusClass_id hfit,
    isZeroMeanRecoverySolution_of_fit zero_mem_modulusClass_id (by simp [f0]) hfit, fun h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := (zeroMisclassificationUpToPerm_iff zhat zstar).mp h
  have h0 := hσ 0; have h1 := hσ 1
  simp only [zhat, zstar, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- Errata counterexample showing the unpermuted level deviation bound fails without
label-permutation alignment (`M = 2`, `n = 2`). -/
theorem exists_counterexample_levelRecovery_without_perm :
    ∃ (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ω : ℝ → ℝ) (fstar fhat : ℝ → ℝ)
      (μstar μhat : Fin 2 → ℝ) (zstar zhat : Fin 2 → Fin 2),
      IsModulusOfContinuity ω ∧ fstar ∈ ModulusClass ℝ ℝ ω ∧
        (∀ i : Fin 2, y i = fstar (x i) + μstar (zstar i)) ∧ Function.Surjective zstar ∧
        ω (pointCloudConnectivity x) < minLevelGap μstar / (2 * (2 : ℕ)) ∧
        IsZeroMeanRecoverySolution x y ω fhat μhat zhat ∧
        ¬ (∀ k : Fin 2, ‖μstar k - μhat k‖ ≤
          2 * ((2 : ℕ) - 1 : ℝ) * ω (labelDistance x zstar) +
            ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, fstar (x i)‖) := by
  let x : Fin 2 → ℝ := ![0, 1]; let f0 : ℝ → ℝ := fun _ ↦ 0
  let μstar : Fin 2 → ℝ := ![0, 10]; let zstar : Fin 2 → Fin 2 := ![0, 1]
  let y : Fin 2 → ℝ := ![0, 10]; let μhat : Fin 2 → ℝ := ![10, 0]
  let zhat : Fin 2 → Fin 2 := ![1, 0]
  have hsurj : Function.Surjective zstar := fun k ↦ by fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hgap : (10 : ℝ) ≤ minLevelGap μstar :=
    minLevelGap_ge_of_forall (by decide) μstar fun k ℓ hne ↦ by
      fin_cases k <;> fin_cases ℓ <;> first | exact absurd rfl hne | simp [μstar]
  have hω_bnd : id (pointCloudConnectivity x) < minLevelGap μstar / (2 * (2 : ℕ)) := by
    have := pointCloudConnectivity_fin_two_le_one; dsimp only [id]; linarith
  have hfit : ∀ i : Fin 2, y i = f0 (x i) + μhat (zhat i) := fun i ↦ by
    fin_cases i <;> simp [y, f0, μhat, zhat]
  refine ⟨x, y, id, f0, f0, μstar, μhat, zstar, zhat, isModulusOfContinuity_id,
    zero_mem_modulusClass_id, fun i ↦ by fin_cases i <;> simp [y, f0, μstar, zstar], hsurj,
    hω_bnd, isZeroMeanRecoverySolution_of_fit zero_mem_modulusClass_id (by simp [f0]) hfit, ?_⟩
  intro h; have h0 := h 0
  have hδ_le : labelDistance x zstar ≤ 1 :=
    (labelDistance_le_pointCloudConnectivity hsurj).trans pointCloudConnectivity_fin_two_le_one
  have hnorm0 : ‖μstar 0 - μhat 0‖ = 10 := by simp [μstar, μhat]
  have hmean0 : ‖(2 : ℝ)⁻¹ • ∑ i : Fin 2, f0 (x i)‖ = 0 := by simp [f0]
  dsimp only [id] at h0; rw [hnorm0, hmean0] at h0; norm_num at h0; linarith

end NonVacuityAndErrata

end Papers.arxiv_2311_05756

end
