module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.MultiFanChain

import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Discrete

/-!
# The Local Fan Inequality and Specializations

Formalization of Theorem 4 (parts (b)–(e)), Claim 1, the unique-uncoloured-edge specialization,
the simple-graph specialization (eq. (7)), and an unconditional non-degenerate joint witness on
$K_3$ from Section 3 of Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
*"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`), under standard Lean
axioms in `namespace Papers.arxiv_2306_04173`.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph Sym2

section LocalFanInequality

variable {α β : Type*} {G : Graph α β}

/-- When no improving Vizing chain exists for `ϕ`, no colour in
`[1, max (d(x) + π(x)) (d(y_i) + π(y_i))]` can be simultaneously missing at `x` and `y_i`. -/
theorem missingColors_inter_eq_empty_of_isMultiFan [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) {i : ℕ} (hi : i < F.length) :
    missingColors G k ϕ x ∩ missingColors G k ϕ (F[i]'hi).2 ∩
      Finset.Icc 1 (max (G.degree x + maxMultiplicityAt G x)
        (G.degree (F[i]'hi).2 + maxMultiplicityAt G (F[i]'hi).2)) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]; intro n hn
  simp only [Finset.mem_inter, Finset.mem_Icc] at hn
  obtain ⟨⟨hn_x, hn_yi⟩, hn1, hn_max⟩ := hn
  let α₀ : ℕ+ := ⟨n, hn1⟩
  obtain ⟨hα_k, hα_mx⟩ := coe_mem_missingColors_iff.mp (show (α₀ : ℕ) ∈ _ from hn_x)
  obtain ⟨_, hα_my⟩ := coe_mem_missingColors_iff.mp (show (α₀ : ℕ) ∈ _ from hn_yi)
  obtain ⟨m, idx, _, hidx0, _, hC⟩ := exists_safeChain_of_isMultiFan hϕ.proper he hF hi
  obtain ⟨hlast, hinc_all, hViz⟩ := isVizingChain_of_fanChain hF hi hidx0 hC
  have hϕ' := isProperLocalKColoring_chainShift_of_isSafeChain hϕ hC
  have hnd := (isPhiChain_iff.mp (isSafeChain_iff.mp hC).1).2.1
  have hmiss {w : α} (hw : IsColorMissing G ϕ w α₀) :
      IsColorMissing G (chainShift ϕ _) w α₀ := fun f hf hfc ↦
    ((chainShift_eq_some_iff_of_nodup hC.1.1 hnd).mp hfc).elim (fun ⟨_, h⟩ ↦ hw hf h)
      fun ⟨r, hr1, _, hcr1⟩ ↦ hα_mx (hinc_all _ (List.getElem_mem hr1)) hcr1
  exact hno_imp _ hViz ⟨hC, Or.inr ⟨α₀, hϕ'.update_some (hlast ▸ hF.2.2.2.1 i hi)
    (hmiss hα_mx) (hmiss hα_my) hn_max hα_k⟩⟩

private lemma exists_improving_vizing_of_kempe_separated [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    {x y_i : α} {e_i : E(G)} (he_i_link : G.IsLink e_i.1 x y_i)
    {C_fan : List E(G)} (hC_fan : IsSafeChain G ϕ C_fan)
    (hlast_fan : C_fan.getLast hC_fan.1.1 = e_i) (hinc_fan : ∀ f ∈ C_fan, G.Inc f.1 x)
    {α₀ β₀ : ℕ+} (hne_αβ : α₀ ≠ β₀) (hα_k : (α₀ : ℕ) ≤ k) (hβ_k : (β₀ : ℕ) ≤ k)
    (hα_loc : (α₀ : ℕ) ≤ G.degree x + maxMultiplicityAt G x)
    (hβ_loc : (β₀ : ℕ) ≤ G.degree y_i + maxMultiplicityAt G y_i)
    (hβ_miss : IsColorMissing G ϕ y_i β₀) (hP_ne : bichromaticPath G ϕ y_i α₀ β₀ ≠ [])
    (hx_notMem : x ∉ bichromaticPathVerts G ϕ y_i α₀ β₀)
    (hα_miss' : IsColorMissing G (chainShift ϕ C_fan) x α₀)
    (hU_pres : ∀ v ∈ bichromaticPathVerts G ϕ y_i α₀ β₀, ∀ f : E(G), G.Inc f.1 v →
      ((chainShift ϕ C_fan f = some α₀ ↔ ϕ f = some α₀) ∧
       (chainShift ϕ C_fan f = some β₀ ↔ ϕ f = some β₀))) :
    ∃ C, IsVizingChain G ϕ C ∧ IsImprovingChain G k ϕ C := by
  classical
  let P := bichromaticPath G ϕ y_i α₀ β₀; let U := bichromaticPathVerts G ϕ y_i α₀ β₀
  let ℓ := P.length; let ϕ' := chainShift ϕ C_fan
  let P' : List E(G) := e_i :: P; let U' : List α := x :: U
  let cStep : ℕ → ℕ+ := fun s ↦ if Even s then α₀ else β₀
  have hℓ_pos : 0 < ℓ := List.length_pos_of_ne_nil hP_ne
  have hϕ' := isProperLocalKColoring_chainShift_of_isSafeChain hϕ hC_fan
  have hU_len : U.length = ℓ + 1 := length_bichromaticPathVerts ϕ y_i α₀ β₀
  have hU0 : U[0]'(by omega) = y_i := bichromaticPathVerts_head ϕ y_i α₀ β₀
  have hU'_len : U'.length = ℓ + 2 := by simp [U', hU_len]
  have hP'_len : P'.length = ℓ + 1 := rfl
  have hP_not_inc_x : ∀ f ∈ P, ¬ G.Inc f.1 x := fun f hf hinc ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hf
    exact (hinc.eq_or_eq_of_isLink (bichromaticPath_isLink_and_color ϕ y_i α₀ β₀ hs).1).elim
      (fun h ↦ hx_notMem (h ▸ List.getElem_mem _)) fun h ↦ hx_notMem (h ▸ List.getElem_mem _)
  have hdisj : ∀ f ∈ C_fan, f ∉ P := fun f hf hfP ↦ hP_not_inc_x f hfP (hinc_fan f hf)
  have hU'_nd : U'.Nodup :=
    List.nodup_cons.mpr ⟨hx_notMem, bichromaticPathVerts_nodup hϕ.proper α₀ hβ_miss⟩
  have hP'_nd : P'.Nodup := List.nodup_cons.mpr
    ⟨fun h ↦ hP_not_inc_x e_i h he_i_link.inc_left, bichromaticPath_nodup ϕ y_i α₀ β₀⟩
  have hP'_link : ∀ s (hs : s < ℓ + 1),
      G.IsLink (P'[s]'(by simp [P']; omega)).1 (U'[s]'(by omega)) (U'[s + 1]'(by omega)) := by
    intro s hs; cases s with
    | zero => change G.IsLink e_i.1 x (U[0]'(by omega)); rw [hU0]; exact he_i_link
    | succ t => exact (bichromaticPath_isLink_and_color ϕ y_i α₀ β₀ (Nat.lt_of_succ_lt_succ hs)).1
  have hP'_col : ∀ s (hs : s < ℓ),
      ϕ' (P'[s + 1]'(by simp [P']; omega)) = some (cStep s) := fun s hs ↦ by
    change chainShift ϕ C_fan (P[s]'hs) = some (cStep s)
    rw [chainShift_of_notMem ϕ C_fan fun hc ↦ hdisj _ hc (List.getElem_mem hs)]
    exact (bichromaticPath_isLink_and_color ϕ y_i α₀ β₀ hs).2
  have hy_i_mem_U : y_i ∈ U := hU0 ▸ List.getElem_mem (by omega)
  have hβ_miss' : IsColorMissing G ϕ' (U'[1]'(by omega)) β₀ := by
    change IsColorMissing G ϕ' (U[0]'(by omega)) β₀; rw [hU0, isColorMissing_iff]
    exact fun f hf hfc ↦ hβ_miss hf ((hU_pres y_i hy_i_mem_U f hf).2.mp hfc)
  obtain ⟨hmiss_step, hsafe_prefix⟩ := alternating_prepended_missing_and_safe hϕ'.proper
    hne_αβ hℓ_pos (hlast_fan ▸ chainShift_getLast ϕ hC_fan.1.1) hP'_nd hU'_len hU'_nd
    hP'_link hP'_col hα_miss' hβ_miss'
  have hglue : ∀ r (hr : r ≤ ℓ), IsSafeChain G ϕ' (P'.take (r + 1)) →
      IsSafeChain G ϕ (C_fan ++ P.take r) ∧ IsVizingChain G ϕ (C_fan ++ P.take r) ∧
        chainShift ϕ (C_fan ++ P.take r) = chainShift ϕ' (P'.take (r + 1)) := by
    intro r _ hsafe_P'
    have hsplit : C_fan = C_fan.dropLast ++ [e_i] := by
      rw [← hlast_fan]; exact (List.dropLast_append_getLast hC_fan.1.1).symm
    have hdisj_dl : ∀ a ∈ C_fan.dropLast, a ∉ e_i :: P.take r := fun a ha hm ↦ by
      rcases List.mem_cons.mp hm with rfl | haP
      · have hnd := (isPhiChain_iff.mp (isSafeChain_iff.mp hC_fan).1).2.1
        rw [hsplit, List.nodup_append] at hnd; exact hnd.2.2 a ha a (List.mem_singleton_self a) rfl
      · exact hdisj a (List.dropLast_subset C_fan ha) (List.mem_of_mem_take haP)
    have hsafe_all : IsSafeChain G ϕ (C_fan ++ P.take r) := by
      have h1 := isSafeChain_append_cons_of_disjoint hdisj_dl
        (hsplit ▸ hC_fan) (by rw [← hsplit]; exact hsafe_P')
      have heq : C_fan.dropLast ++ e_i :: P.take r = C_fan ++ P.take r := by
        rw [← List.singleton_append, ← List.append_assoc, ← hsplit]
      exact heq ▸ h1
    have hsh : chainShift ϕ (C_fan ++ P.take r) = chainShift ϕ' (P'.take (r + 1)) := by
      conv_lhs => rw [hsplit, List.append_assoc, List.singleton_append]
      rw [chainShift_append_cons, ← hsplit]; rfl
    exact ⟨hsafe_all, ⟨(isSafeChain_iff.mp hsafe_all).1, C_fan, hC_fan.1.1, x, y_i, hinc_fan,
      hlast_fan ▸ he_i_link, he_i_link.ne.symm, Or.inr ⟨α₀, β₀, r, hne_αβ, hβ_miss, rfl⟩⟩, hsh⟩
  by_cases hall : ∀ s (hs : s ≤ ℓ),
      (cStep s : ℕ) ≤ G.degree (U'[s]'(by omega)) + maxMultiplicityAt G (U'[s]'(by omega))
  · obtain ⟨hsafe_C, hViz_C, hshift_C⟩ :=
      hglue ℓ le_rfl (hsafe_prefix ℓ le_rfl fun t ht ↦ hall t (Nat.le_of_lt ht))
    have htake_P' : P'.take (ℓ + 1) = P' := by rw [← hP'_len, List.take_length]
    rw [htake_P'] at hshift_C
    have hϕ'' := isProperLocalKColoring_chainShift_of_isSafeChain hϕ hsafe_C
    have hlast_C : (C_fan ++ P.take ℓ).getLast hsafe_C.1.1 =
        P'[ℓ]'(by rw [hP'_len]; omega) := by
      have hcons_last : ∀ (L : List E(G)) (hL : L ≠ []),
          L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos) =
            (e_i :: L)[L.length]'(by simp)
        | [], hL => absurd rfl hL
        | _ :: _, _ => rfl
      simp only [show P.take ℓ = P from List.take_length, P']
      rw [List.getLast_append_of_ne_nil _ hP_ne, List.getLast_eq_getElem]
      exact hcons_last P hP_ne
    have hmiss_end_ϕ : IsColorMissing G ϕ (U'[ℓ + 1]'(by omega)) (cStep ℓ) := by
      have hend_eq : U'[ℓ + 1]'(by omega) = bichromaticPathEnd G ϕ y_i α₀ β₀ := by
        rw [bichromaticPathEnd_def, List.getLast_eq_getElem]; simp only [U', List.getElem_cons_succ]
        congr 1; rw [length_bichromaticPathVerts]; simp [ℓ, P]
      exact hend_eq ▸ bichromaticPathEnd_isColorMissing hϕ.proper hne_αβ hβ_miss
    have hmiss_end : IsColorMissing G (chainShift ϕ' P') (U'[ℓ + 1]'(by omega)) (cStep ℓ) := by
      intro f hf hfc
      rcases (chainShift_eq_some_iff_of_nodup (List.cons_ne_nil _ _) hP'_nd).mp hfc with
        ⟨_, hfc'⟩ | ⟨r, hr1, hrf, _⟩
      · have hpres :=
          hU_pres _ (by simp only [U', List.getElem_cons_succ]; exact List.getElem_mem _) f hf
        have horig : ϕ f = some (cStep ℓ) := by
          by_cases hev : Even ℓ <;> simp only [cStep, hev, ↓reduceIte] at hfc' ⊢
          · exact hpres.1.mp hfc'
          · exact hpres.2.mp hfc'
        exact hmiss_end_ϕ hf horig
      · rw [hP'_len] at hr1; subst hrf
        have := (hf.eq_or_eq_of_isLink (hP'_link r (by omega))).imp
          (fun h ↦ (List.Nodup.getElem_inj_iff hU'_nd).mp h.symm)
          (fun h ↦ (List.Nodup.getElem_inj_iff hU'_nd).mp h.symm)
        omega
    have hmiss_left : IsColorMissing G (chainShift ϕ' P') (U'[ℓ]'(by omega)) (cStep ℓ) := by
      have hm := hmiss_step ℓ le_rfl
      change IsColorMissing G (chainShift ϕ' (P'.take (ℓ + 1))) (U'[ℓ]'(by omega)) (cStep ℓ) at hm
      rwa [htake_P'] at hm
    have hc_k : (cStep ℓ : ℕ) ≤ k := by dsimp only [cStep]; split_ifs <;> assumption
    exact ⟨C_fan ++ P.take ℓ, hViz_C, hsafe_C, Or.inr ⟨cStep ℓ, hlast_C.symm ▸
      hϕ''.update_some (hP'_link ℓ (Nat.lt_succ_self ℓ))
        (hshift_C ▸ hmiss_left) (hshift_C ▸ hmiss_end) (le_max_of_le_left (hall ℓ le_rfl)) hc_k⟩⟩
  · push Not at hall
    have hex : ∃ s, s ≤ ℓ ∧ ∀ (hu : s < U'.length),
        G.degree (U'[s]'hu) + maxMultiplicityAt G (U'[s]'hu) < (cStep s : ℕ) :=
      let ⟨s, hs, hlt⟩ := hall; ⟨s, hs, fun _ ↦ hlt⟩
    let s := Nat.find hex
    have hs_le : s ≤ ℓ := (Nat.find_spec hex).1
    have hs_fn : ∀ (hu : s < U'.length),
        G.degree (U'[s]'hu) + maxMultiplicityAt G (U'[s]'hu) < (cStep s : ℕ) :=
      (Nat.find_spec hex).2
    have hs_gt : G.degree (U'[s]'(by omega)) + maxMultiplicityAt G (U'[s]'(by omega)) <
        (cStep s : ℕ) := hs_fn (by omega)
    have hs_ge_two : 2 ≤ s := by
      by_contra hlt2; rcases (show s = 0 ∨ s = 1 by omega) with hs0 | hs1
      · have h0 := (hs0 ▸ hs_fn) (by omega)
        change G.degree x + maxMultiplicityAt G x < (α₀ : ℕ) at h0; omega
      · have h1 := (hs1 ▸ hs_fn) (by omega)
        have hc1 : cStep 1 = β₀ := by simp [cStep]
        rw [show U'[1]'(by omega) = y_i from hU0, hc1] at h1; omega
    have hmin : ∀ t (ht : t < s), (cStep t : ℕ) ≤
        G.degree (U'[t]'(by omega)) + maxMultiplicityAt G (U'[t]'(by omega)) := fun t ht ↦ by
      by_contra hnot; push Not at hnot
      exact Nat.find_min hex ht ⟨(Nat.le_of_lt ht).trans hs_le, fun _ ↦ hnot⟩
    have hsafe_s1 : IsSafeChain G ϕ' (P'.take s) :=
      (show (s - 1) + 1 = s by omega) ▸ hsafe_prefix (s - 1) (by omega) fun t ht ↦ hmin t (by omega)
    have hsafe_s2 : IsSafeChain G ϕ' (P'.take (s - 1)) :=
      (show (s - 2) + 1 = s - 1 by omega) ▸
        hsafe_prefix (s - 2) (by omega) fun t ht ↦ hmin t (by omega)
    obtain ⟨hsafe_trunc, hViz_trunc, hshift_trunc⟩ :=
      hglue (s - 1) (by omega) (by simpa [show s - 1 + 1 = s by omega] using hsafe_s1)
    obtain ⟨hsafe_prev, _, hshift_prev⟩ :=
      hglue (s - 2) (by omega) (by simpa [show s - 2 + 1 = s - 1 by omega] using hsafe_s2)
    have hshift_ψ : chainShift ϕ (C_fan ++ P.take (s - 2)) = chainShift ϕ' (P'.take (s - 1)) := by
      rw [hshift_prev, show s - 2 + 1 = s - 1 by omega]
    have hcol_eb : ϕ' (P'[s - 1]'(by omega)) = some (cStep s) := by
      have h2 : Even s ↔ Even (s - 2) := by
        simpa [show s - 2 + 2 = s by omega] using
          (by rw [Nat.even_add_one, Nat.even_add_one, not_not] : Even ((s - 2) + 2) ↔ Even (s - 2))
      have hc_eq : cStep (s - 2) = cStep s := by dsimp only [cStep]; simp [h2]
      simpa [show s - 2 + 1 = s - 1 by omega, hc_eq] using hP'_col (s - 2) (by omega)
    have hlt_pot := potential_chainShift_take_lt hP'_nd hs_ge_two (by omega) hsafe_s1
      (hshift_ψ ▸ isProperLocalKColoring_chainShift_of_isSafeChain hϕ hsafe_prev)
      (by simpa [show s - 2 + 1 = s - 1 by omega] using (hP'_link (s - 2) (by omega)).symm)
      (by simpa [show s - 1 + 1 = s by omega] using hP'_link (s - 1) (by omega)) hcol_eb hs_gt
    refine ⟨C_fan ++ P.take (s - 1), hViz_trunc, hsafe_trunc, Or.inl ?_⟩
    rw [hshift_trunc, show s - 1 + 1 = s by omega]
    exact hlt_pot.trans_le (hshift_ψ ▸ potential_chainShift_le_of_isSafeChain hϕ hsafe_prev)

/-- When no improving Vizing chain exists for `ϕ`, for every `i < F.length`, every safe colour
`α₀` at `x`, and every safe colour `β₀` at `(F[i]).2`, the maximal `(α₀, β₀)`-bichromatic path
starting at `(F[i]).2` ends at `x`. -/
theorem bichromaticPathEnd_eq_of_isMultiFan [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) {i : ℕ} (hi : i < F.length) {α₀ β₀ : ℕ+}
    (hα : (α₀ : ℕ) ∈ safeColors G k ϕ x)
    (hβ : (β₀ : ℕ) ∈ safeColors G k ϕ (F[i]'hi).2) :
    bichromaticPathEnd G ϕ (F[i]'hi).2 α₀ β₀ = x := by
  induction i using Nat.strong_induction_on generalizing α₀ β₀ with
  | ind i ih =>
    by_contra hend
    let y_i := (F[i]'hi).2
    obtain ⟨hα_k, hα_loc, hα_miss⟩ := coe_mem_safeColors_iff.mp hα
    obtain ⟨hβ_k, hβ_loc, hβ_miss⟩ := coe_mem_safeColors_iff.mp hβ
    have hnot_both {γ : ℕ+} (hγk : (γ : ℕ) ≤ k) (hγx : IsColorMissing G ϕ x γ)
        (hγy : IsColorMissing G ϕ y_i γ)
        (hγl : (γ : ℕ) ≤ max (G.degree x + maxMultiplicityAt G x)
          (G.degree y_i + maxMultiplicityAt G y_i)) : False := by
      have hm : (γ : ℕ) ∈ missingColors G k ϕ x ∩ missingColors G k ϕ y_i ∩
          Finset.Icc 1 (max (G.degree x + maxMultiplicityAt G x)
            (G.degree y_i + maxMultiplicityAt G y_i)) :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨coe_mem_missingColors_iff.mpr ⟨hγk, hγx⟩, coe_mem_missingColors_iff.mpr ⟨hγk, hγy⟩⟩,
          Finset.mem_Icc.mpr ⟨γ.pos, hγl⟩⟩
      rw [missingColors_inter_eq_empty_of_isMultiFan hϕ hno_imp he hF hi] at hm
      exact Finset.notMem_empty _ hm
    have hne_αβ : α₀ ≠ β₀ :=
      fun h ↦ hnot_both hα_k hα_miss (h ▸ hβ_miss) (le_max_of_le_left hα_loc)
    have hP_ne : bichromaticPath G ϕ y_i α₀ β₀ ≠ [] := fun hnil ↦
      hnot_both hα_k hα_miss ((bichromaticPath_eq_nil_iff ϕ y_i α₀ β₀).mp hnil)
        (le_max_of_le_left hα_loc)
    obtain ⟨hx_notMem, hnot_reach⟩ :=
      not_mem_and_not_reachable_bichromaticPathVerts hϕ.proper hne_αβ hα_miss hβ_miss hend
    obtain ⟨m, idx, hanti, hidx0, _, hC_fan⟩ := exists_safeChain_of_isMultiFan hϕ.proper he hF hi
    obtain ⟨hlast_fan, hinc_fan, _⟩ := isVizingChain_of_fanChain hF hi hidx0 hC_fan
    let C_fan := List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1
    have hnd_fan := (isPhiChain_iff.mp (isSafeChain_iff.mp hC_fan).1).2.1
    have hα_miss' : IsColorMissing G (chainShift ϕ C_fan) x α₀ := fun f hf hfc ↦
      ((chainShift_eq_some_iff_of_nodup hC_fan.1.1 hnd_fan).mp hfc).elim
        (fun ⟨_, hfc0⟩ ↦ hα_miss hf hfc0)
        fun ⟨r, hr1, _, hcr1⟩ ↦ hα_miss (hinc_fan _ (List.getElem_mem hr1)) hcr1
    have hU_pres : ∀ v ∈ bichromaticPathVerts G ϕ y_i α₀ β₀, ∀ f : E(G), G.Inc f.1 v →
        ((chainShift ϕ C_fan f = some α₀ ↔ ϕ f = some α₀) ∧
         (chainShift ϕ C_fan f = some β₀ ↔ ϕ f = some β₀)) := by
      intro v hv f hfv
      have hvx : v ≠ x := fun h ↦ hx_notMem (h ▸ hv)
      by_cases hfC : f ∈ C_fan
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hfC
        let rFin : Fin (m + 1) := ⟨r, by simpa [C_fan] using hr⟩
        let t := (idx rFin.rev).1; have ht : t < F.length := (idx rFin.rev).2
        have hfr_eq : C_fan[r]'hr = (F[t]'ht).1 := List.getElem_ofFn _
        have hlink_t : G.IsLink (C_fan[r]'hr).1 x (F[t]'ht).2 := hfr_eq ▸ hF.2.2.2.1 t ht
        have hvt : v = (F[t]'ht).2 := (hfv.eq_or_eq_of_isLink hlink_t).resolve_left hvx
        have hlink_xv : G.IsLink (C_fan[r]'hr).1 x v := hvt ▸ hlink_t
        have hno_αβ : ϕ (C_fan[r]'hr) ≠ some α₀ ∧ ϕ (C_fan[r]'hr) ≠ some β₀ :=
          ⟨fun hc ↦ hnot_reach v hv (SimpleGraph.Adj.reachable
            (kempeSimpleGraph_adj.mpr ⟨hvx.symm, C_fan[r]'hr, hlink_xv, Or.inl hc⟩)),
           fun hc ↦ hnot_reach v hv (SimpleGraph.Adj.reachable
            (kempeSimpleGraph_adj.mpr ⟨hvx.symm, C_fan[r]'hr, hlink_xv, Or.inr hc⟩))⟩
        refine ⟨⟨fun hsh ↦ False.elim ?_, fun hc ↦ absurd hc hno_αβ.1⟩,
          ⟨fun hsh ↦ False.elim ?_, fun hc ↦ absurd hc hno_αβ.2⟩⟩
        · exact ((chainShift_eq_some_iff_of_nodup hC_fan.1.1 hnd_fan).mp hsh).elim
            (fun ⟨hn, _⟩ ↦ hn hfC)
            fun ⟨_, hr'1, _, hcr'1⟩ ↦ hα_miss (hinc_fan _ (List.getElem_mem hr'1)) hcr'1
        · rcases (chainShift_eq_some_iff_of_nodup hC_fan.1.1 hnd_fan).mp hsh with
            ⟨hn, _⟩ | ⟨r', hr'1, heq, hcr'1⟩
          · exact hn hfC
          · obtain rfl : r = r' := ((List.Nodup.getElem_inj_iff hnd_fan).mp heq).symm
            have hstep_r := (isSafeChain_iff.mp hC_fan).2 r hr'1
            obtain ⟨x₀, y₀, _, c₀, hxy₀, hxz₀, _, _, hce₀, hloc₀, hmiss₀⟩ :=
              isSafeTwoChain_iff.mp hstep_r
            obtain rfl : x = x₀ := (existsUnique_shared_of_isSafeTwoChain hstep_r).unique
              ⟨hlink_xv.inc_left, hinc_fan _ (List.getElem_mem hr'1)⟩
              ⟨hxy₀.inc_left, hxz₀.inc_left⟩
            obtain rfl : v = y₀ := hlink_xv.right_unique hxy₀
            have hnot_take := getElem_notMem_take hnd_fan hr'1 (le_refl (r + 1))
            rw [chainShift_of_notMem ϕ _ hnot_take] at hce₀
            obtain rfl : β₀ = c₀ := (Option.some.inj (hce₀.symm.trans hcr'1)).symm
            have hmiss_v : IsColorMissing G ϕ v β₀ := fun g hgv hgβ ↦ by
              by_cases hg_take : g ∈ C_fan.take (r + 1)
              · exact hnot_take ((isProperPartialColoring_iff.mp hϕ.proper
                  (hinc_fan g (List.mem_of_mem_take hg_take))
                  (hinc_fan _ (List.getElem_mem hr'1)) hgβ hcr'1) ▸ hg_take)
              · exact hmiss₀ hgv (by rwa [chainShift_of_notMem ϕ _ hg_take])
            have ht_lt_i : t < i := by
              have hrev_pos : (0 : Fin (m + 1)) < rFin.rev := by
                rw [← Fin.rev_last m, Fin.rev_lt_rev]
                exact Fin.lt_def.mpr (by simp only [rFin, Fin.val_last]; simp at hr'1; omega)
              have hlt_fin := hanti hrev_pos; rw [hidx0] at hlt_fin; exact hlt_fin
            have hend_t : bichromaticPathEnd G ϕ v α₀ β₀ = x :=
              hvt ▸ ih t ht_lt_i ht hα
                (hvt ▸ coe_mem_safeColors_iff.mpr ⟨hβ_k, hloc₀, hmiss_v⟩)
            exact hnot_reach v hv
              (hend_t ▸ reachable_kempeSimpleGraph_bichromaticPathEnd ϕ v α₀ β₀).symm
      · rw [chainShift_of_notMem ϕ C_fan hfC]; exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨C, hViz, himp⟩ := exists_improving_vizing_of_kempe_separated hϕ
      (hF.2.2.2.1 i hi) hC_fan hlast_fan hinc_fan hne_αβ hα_k hβ_k hα_loc hβ_loc hβ_miss
      hP_ne hx_notMem hα_miss' hU_pres
    exact hno_imp C hViz himp

/-- When `G.maxIncidenceCount ≤ k` and no improving Vizing chain exists for `ϕ`, distinct vertices
`(F[i]).2 ≠ (F[j]).2` in a multi-fan `F` have disjoint safe-colour sets. -/
theorem safeColors_inter_eq_empty_of_isMultiFan [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) {i j : ℕ} (hi : i < F.length) (hj : j < F.length)
    (hne : (F[i]'hi).2 ≠ (F[j]'hj).2) :
    safeColors G k ϕ (F[i]'hi).2 ∩ safeColors G k ϕ (F[j]'hj).2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
  obtain ⟨hbi, hbj⟩ := Finset.mem_inter.mp hb
  let β₀ : ℕ+ := ⟨b, (mem_safeColors_iff.mp hbi).1⟩
  have hdeg_x := maxIncidenceCount_le_iff_degree_le.mp hΔ x hF.inc_head.vertex_mem
  obtain ⟨a, ha⟩ := safeColors_nonempty_of_none hdeg_x hF.inc_head he
  let α₀ : ℕ+ := ⟨a, (mem_safeColors_iff.mp ha).1⟩
  exact not_bichromaticPathEnd_eq_both hϕ.proper
    (hF.2.2.2.1 i hi).ne (hF.2.2.2.1 j hj).ne hne
    (coe_mem_safeColors_iff.mp (show (α₀ : ℕ) ∈ _ from ha)).2.2
    (coe_mem_safeColors_iff.mp (show (β₀ : ℕ) ∈ _ from hbi)).2.2
    (coe_mem_safeColors_iff.mp (show (β₀ : ℕ) ∈ _ from hbj)).2.2
    ⟨bichromaticPathEnd_eq_of_isMultiFan hϕ hno_imp he hF hi ha hbi,
      bichromaticPathEnd_eq_of_isMultiFan hϕ hno_imp he hF hj ha hbj⟩

/-- The finite set $\Gamma := \{\phi(e_1), \dots, \phi(e_{p-1})\}$ of colours appearing on the
positive-index edges of a multi-fan `F`. -/
@[expose, nolint defsWithUnderscore]
def multiFanEdgeColors (ϕ : E(G) → Option ℕ+) (F : List (E(G) × α)) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin F.length ↦ 1 ≤ i.1)).biUnion fun i ↦
    match ϕ (F[i.1]'i.2).1 with
    | none => ∅
    | some c => {(c : ℕ)}

theorem multiFanEdgeColors_def (ϕ : E(G) → Option ℕ+) (F : List (E(G) × α)) :
    multiFanEdgeColors ϕ F =
      (Finset.univ.filter (fun i : Fin F.length ↦ 1 ≤ i.1)).biUnion fun i ↦
        match ϕ (F[i.1]'i.2).1 with
        | none => ∅
        | some c => {(c : ℕ)} := rfl

@[simp, grind =]
theorem mem_multiFanEdgeColors_iff {ϕ : E(G) → Option ℕ+} {F : List (E(G) × α)} {n : ℕ} :
    n ∈ multiFanEdgeColors ϕ F ↔
      ∃ (i : ℕ) (hi : i < F.length) (c : ℕ+),
        1 ≤ i ∧ ϕ (F[i]'hi).1 = some c ∧ (c : ℕ) = n := by
  rw [multiFanEdgeColors_def, Finset.mem_biUnion]
  refine ⟨fun ⟨⟨i, hi⟩, hmem, hn⟩ ↦ ?_, fun ⟨i, hi, c, hi1, hc, hcn⟩ ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hcol : ϕ (F[i]'hi).1 with
    | none => simp [hcol] at hn
    | some c => simp only [hcol, Finset.mem_singleton] at hn; exact ⟨i, hi, c, hmem, hcol, hn.symm⟩
  · exact ⟨⟨i, hi⟩, by simp [hi1], by simp [hc, hcn]⟩

/-- Under a proper partial colouring `ϕ`, `multiFanEdgeColors ϕ F` has cardinality
`F.length - 1`. -/
theorem card_multiFanEdgeColors {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {e : E(G)} {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) :
    (multiFanEdgeColors ϕ F).card = F.length - 1 := by
  let S : Finset (Fin F.length) := Finset.univ.filter fun i : Fin F.length ↦ 1 ≤ i.1
  have hS_card : S.card = F.length - 1 := by
    rw [Finset.card_bij (fun (i : Fin F.length) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩), Nat.card_Ico]
  rw [← hS_card]; symm
  refine Finset.card_bij (fun (i : Fin F.length) _ ↦ match ϕ (F[i.1]'i.2).1 with
      | none => 0 | some c => (c : ℕ)) ?_ ?_ ?_
  · intro i hi; have hi1 : 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    obtain ⟨_, _, c, hc, _⟩ := hF.2.2.2.2 i.1 i.2 hi1
    simp only [hc]; exact mem_multiFanEdgeColors_iff.mpr ⟨i.1, i.2, c, hi1, hc, rfl⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨_, _, c₁, hc₁, _⟩ := hF.2.2.2.2 i₁.1 i₁.2 (Finset.mem_filter.mp hi₁).2
    obtain ⟨_, _, c₂, hc₂, _⟩ := hF.2.2.2.2 i₂.1 i₂.2 (Finset.mem_filter.mp hi₂).2
    simp only [hc₁, hc₂] at heq; obtain rfl : c₁ = c₂ := PNat.coe_injective heq
    exact Fin.ext (hF.fst_inj i₁.2 i₂.2 (isProperPartialColoring_iff.mp hϕ
      (hF.2.2.2.1 i₁.1 i₁.2).inc_left (hF.2.2.2.1 i₂.1 i₂.2).inc_left hc₁ hc₂))
  · intro n hn; obtain ⟨i, hi, c, hi1, hc, rfl⟩ := mem_multiFanEdgeColors_iff.mp hn
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, by simp [hc]⟩

/-- For a maximal multi-fan `F` under no improving Vizing chain,
`multiFanEdgeColors ϕ F = (multiFanVertexFinset F).biUnion (safeColors G k ϕ)`. -/
theorem multiFanEdgeColors_eq_biUnion_safeColors [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMaximalMultiFan G k ϕ e x F) :
    multiFanEdgeColors ϕ F = (multiFanVertexFinset F).biUnion (safeColors G k ϕ) := by
  ext n; rw [mem_multiFanEdgeColors_iff, Finset.mem_biUnion]
  refine ⟨fun ⟨i, hi, c, hi1, hc, hcn⟩ ↦ ?_, fun ⟨z, hz, hn⟩ ↦ ?_⟩
  · obtain ⟨j, hj, c', hc', hsafe'⟩ := hF.1.2.2.2.2 i hi hi1
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    exact ⟨(F[j]'(hj.trans hi)).2,
      mem_multiFanVertexFinset_iff_getElem.mpr ⟨j, hj.trans hi, rfl⟩, hcn ▸ hsafe'⟩
  · obtain ⟨i, hi, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp hz
    let β₀ : ℕ+ := ⟨n, (mem_safeColors_iff.mp hn).1⟩
    obtain ⟨hβ_k, hβ_loc, hβ_miss⟩ := coe_mem_safeColors_iff.mp (show (β₀ : ℕ) ∈ _ from hn)
    have hnot_miss_x : ¬ IsColorMissing G ϕ x β₀ := fun hmx ↦ by
      have hmem : (β₀ : ℕ) ∈ missingColors G k ϕ x ∩ missingColors G k ϕ (F[i]'hi).2 ∩
          Finset.Icc 1 (max (G.degree x + maxMultiplicityAt G x)
            (G.degree (F[i]'hi).2 + maxMultiplicityAt G (F[i]'hi).2)) :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨coe_mem_missingColors_iff.mpr ⟨hβ_k, hmx⟩,
            coe_mem_missingColors_iff.mpr ⟨hβ_k, hβ_miss⟩⟩,
          Finset.mem_Icc.mpr ⟨β₀.pos, le_max_of_le_right hβ_loc⟩⟩
      rw [missingColors_inter_eq_empty_of_isMultiFan hϕ hno_imp he hF.1 hi] at hmem
      exact Finset.notMem_empty _ hmem
    rw [isColorMissing_iff] at hnot_miss_x; push Not at hnot_miss_x
    obtain ⟨e', ⟨y', hlink'⟩, hcol'⟩ := hnot_miss_x
    obtain ⟨j, hj_map, hj_eq⟩ :=
      List.mem_iff_getElem.mp (mem_of_isMaximalMultiFan hF hlink' hcol' hz hn)
    rw [List.length_map] at hj_map; rw [List.getElem_map] at hj_eq
    have hj_pos : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [hF.1.2.2.1 hF.1.1] at hj_eq; subst hj_eq; cases he.symm.trans hcol'
      · exact hpos
    exact ⟨j, hj_map, β₀, hj_pos, hj_eq.symm ▸ hcol', rfl⟩

/-- When `G.maxIncidenceCount ≤ k` and no improving Vizing chain exists for `ϕ`, any maximal
multi-fan `F` at `x` visits at least two distinct non-pivot vertices. -/
theorem card_multiFanVertexFinset_ge_two_of_isMaximalMultiFan [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMaximalMultiFan G k ϕ e x F) : 2 ≤ (multiFanVertexFinset F).card := by
  have h0 : 0 < F.length := List.length_pos_of_ne_nil hF.1.1
  let y₀ := (F[0]'h0).2; have hy₀_link := hF.1.isLink_head
  have hy₀_mem := mem_multiFanVertexFinset_iff_getElem.mpr ⟨0, h0, rfl⟩
  have hdeg_y₀ := maxIncidenceCount_le_iff_degree_le.mp hΔ y₀ hy₀_link.right_mem
  obtain ⟨n, hn⟩ := safeColors_nonempty_of_none hdeg_y₀ hy₀_link.inc_right he
  have hn_edge : n ∈ multiFanEdgeColors ϕ F := by
    rw [multiFanEdgeColors_eq_biUnion_safeColors hϕ hno_imp he hF]
    exact Finset.mem_biUnion.mpr ⟨y₀, hy₀_mem, hn⟩
  obtain ⟨j, hj, c, _, hcj, rfl⟩ := mem_multiFanEdgeColors_iff.mp hn_edge
  refine Finset.one_lt_card.mpr
    ⟨y₀, hy₀_mem, (F[j]'hj).2, mem_multiFanVertexFinset_iff_getElem.mpr ⟨j, hj, rfl⟩, fun heq ↦
      (coe_mem_safeColors_iff.mp hn).2.2 (heq ▸ (hF.1.2.2.2.1 j hj).inc_right) hcj⟩

/-- **Local Fan Inequality (sum bound)**: for any maximal multi-fan `F` at `x` under
`G.maxIncidenceCount ≤ k` and no improving Vizing chain, the signed sum of
`π_F(x, z) - min k (d(z) + π(z)) + d_ϕ(z)` over `z ∈ multiFanVertexFinset F` is at least `1`. -/
theorem local_fan_inequality_sum [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMaximalMultiFan G k ϕ e x F) :
    (1 : ℤ) ≤ ∑ z ∈ multiFanVertexFinset F,
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ)) := by
  have hdisj : (multiFanVertexFinset F : Set α).PairwiseDisjoint (safeColors G k ϕ) := by
    intro z₁ hz₁ z₂ hz₂ hne
    obtain ⟨i, hi, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp (Finset.mem_coe.mp hz₁)
    obtain ⟨j, hj, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp (Finset.mem_coe.mp hz₂)
    exact Finset.disjoint_iff_inter_eq_empty.mpr
      (safeColors_inter_eq_empty_of_isMultiFan hΔ hϕ hno_imp he hF.1 hi hj hne)
  have hcard_eq : F.length - 1 = ∑ z ∈ multiFanVertexFinset F, (safeColors G k ϕ z).card := by
    rw [← card_multiFanEdgeColors hϕ.proper hF.1,
      multiFanEdgeColors_eq_biUnion_safeColors hϕ hno_imp he hF, Finset.card_biUnion hdisj]
  have hsum_mult : ∑ z ∈ multiFanVertexFinset F,
      ((multiFanGraph G F).edgeMultiplicity x z : ℤ) = (F.length : ℤ) := by
    exact_mod_cast sum_edgeMultiplicity_multiFanGraph_eq_length hF.1
  have hlen_pos : 1 ≤ F.length := List.length_pos_of_ne_nil hF.1.1
  have hcard_int : ∑ z ∈ multiFanVertexFinset F, ((safeColors G k ϕ z).card : ℤ) =
      (F.length : ℤ) - 1 := by
    have hcast : ((F.length - 1 : ℕ) : ℤ) = (F.length : ℤ) - 1 := by omega
    rw [← hcast, hcard_eq, Nat.cast_sum]
  have hpig : ∑ z ∈ multiFanVertexFinset F,
        ((min k (G.degree z + maxMultiplicityAt G z) : ℤ) - (coloredDegree G ϕ z : ℤ)) ≤
      ∑ z ∈ multiFanVertexFinset F, ((safeColors G k ϕ z).card : ℤ) :=
    Finset.sum_le_sum fun z _ ↦ by
      have := min_le_card_safeColors_add_coloredDegree (G := G) k ϕ z; omega
  have hrewrite : ∑ z ∈ multiFanVertexFinset F,
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ)) =
      (∑ z ∈ multiFanVertexFinset F, ((multiFanGraph G F).edgeMultiplicity x z : ℤ)) -
      ∑ z ∈ multiFanVertexFinset F,
        ((min k (G.degree z + maxMultiplicityAt G z) : ℤ) - (coloredDegree G ϕ z : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by omega
  rw [hrewrite, hsum_mult]; omega

/-- **Local Fan Inequality**: unified five-part theorem for a multi-fan `F` at `x` with respect to
an uncoloured edge `e` and a proper local `[k]`-colouring `ϕ` admitting no improving Vizing chain
when `G.maxIncidenceCount ≤ k`. -/
theorem local_fan_inequality [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) :
    (∀ (i : ℕ) (hi : i < F.length),
      ∃ (m : ℕ) (idx : Fin (m + 1) → Fin F.length),
        StrictAnti idx ∧ idx 0 = ⟨i, hi⟩ ∧
        idx (Fin.last m) = ⟨0, List.length_pos_of_ne_nil hF.1⟩ ∧
        IsSafeChain G ϕ (List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1)) ∧
    (∀ (i : ℕ) (hi : i < F.length),
      missingColors G k ϕ x ∩ missingColors G k ϕ (F[i]'hi).2 ∩
        Finset.Icc 1 (max (G.degree x + maxMultiplicityAt G x)
          (G.degree (F[i]'hi).2 + maxMultiplicityAt G (F[i]'hi).2)) = ∅) ∧
    (∀ (i : ℕ) (hi : i < F.length) (α₀ β₀ : ℕ+),
      (α₀ : ℕ) ∈ safeColors G k ϕ x → (β₀ : ℕ) ∈ safeColors G k ϕ (F[i]'hi).2 →
      bichromaticPathEnd G ϕ (F[i]'hi).2 α₀ β₀ = x) ∧
    (∀ (i j : ℕ) (hi : i < F.length) (hj : j < F.length),
      (F[i]'hi).2 ≠ (F[j]'hj).2 →
      safeColors G k ϕ (F[i]'hi).2 ∩ safeColors G k ϕ (F[j]'hj).2 = ∅) ∧
    (IsMaximalMultiFan G k ϕ e x F →
      2 ≤ (multiFanVertexFinset F).card ∧
      (1 : ℤ) ≤ ∑ z ∈ multiFanVertexFinset F,
        (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
          (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ))) :=
  ⟨fun _ hi ↦ exists_safeChain_of_isMultiFan hϕ.proper he hF hi,
    fun _ hi ↦ missingColors_inter_eq_empty_of_isMultiFan hϕ hno_imp he hF hi,
    fun _ hi _ _ hα hβ ↦ bichromaticPathEnd_eq_of_isMultiFan hϕ hno_imp he hF hi hα hβ,
    fun _ _ hi hj hne ↦ safeColors_inter_eq_empty_of_isMultiFan hΔ hϕ hno_imp he hF hi hj hne,
    fun hmax ↦ ⟨card_multiFanVertexFinset_ge_two_of_isMaximalMultiFan hΔ hϕ hno_imp he hmax,
      local_fan_inequality_sum hΔ hϕ hno_imp he hmax⟩⟩

/-- Explicit `2 ≤ k` binder variant of `local_fan_inequality` matching Theorem 4. -/
theorem local_fan_inequality_of_two_le [G.Loopless] [Finite E(G)] {k : ℕ} (_hk : 2 ≤ k)
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMultiFan G k ϕ e x F) :
    (∀ (i : ℕ) (hi : i < F.length),
      ∃ (m : ℕ) (idx : Fin (m + 1) → Fin F.length),
        StrictAnti idx ∧ idx 0 = ⟨i, hi⟩ ∧
        idx (Fin.last m) = ⟨0, List.length_pos_of_ne_nil hF.1⟩ ∧
        IsSafeChain G ϕ (List.ofFn fun r : Fin (m + 1) ↦ (F[(idx r.rev).1]'(idx r.rev).2).1)) ∧
    (∀ (i : ℕ) (hi : i < F.length),
      missingColors G k ϕ x ∩ missingColors G k ϕ (F[i]'hi).2 ∩
        Finset.Icc 1 (max (G.degree x + maxMultiplicityAt G x)
          (G.degree (F[i]'hi).2 + maxMultiplicityAt G (F[i]'hi).2)) = ∅) ∧
    (∀ (i : ℕ) (hi : i < F.length) (α₀ β₀ : ℕ+),
      (α₀ : ℕ) ∈ safeColors G k ϕ x → (β₀ : ℕ) ∈ safeColors G k ϕ (F[i]'hi).2 →
      bichromaticPathEnd G ϕ (F[i]'hi).2 α₀ β₀ = x) ∧
    (∀ (i j : ℕ) (hi : i < F.length) (hj : j < F.length),
      (F[i]'hi).2 ≠ (F[j]'hj).2 →
      safeColors G k ϕ (F[i]'hi).2 ∩ safeColors G k ϕ (F[j]'hj).2 = ∅) ∧
    (IsMaximalMultiFan G k ϕ e x F →
      2 ≤ (multiFanVertexFinset F).card ∧
      (1 : ℤ) ≤ ∑ z ∈ multiFanVertexFinset F,
        (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
          (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ))) :=
  local_fan_inequality hΔ hϕ hno_imp he hF

/-- Specialization of the Local Fan Inequality when `e` is the unique uncoloured edge of `G`:
`2 ≤ ∑_{z ∈ V(F)} (π_F(x, z) - min (k - d(z)) π(z))`. -/
theorem local_fan_inequality_of_unique_uncolored [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) (huniq : ∀ f : E(G), f ≠ e → (ϕ f).isSome)
    {x : α} {F : List (E(G) × α)} (hF : IsMaximalMultiFan G k ϕ e x F) :
    (2 : ℤ) ≤ ∑ z ∈ multiFanVertexFinset F,
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min (k - G.degree z) (maxMultiplicityAt G z) : ℤ)) := by
  classical
  have hsum := local_fan_inequality_sum hΔ hϕ hno_imp he hF
  have h0 : 0 < F.length := List.length_pos_of_ne_nil hF.1.1
  let y₀ := (F[0]'h0).2; have hy₀_link := hF.1.isLink_head
  have hy₀_mem := mem_multiFanVertexFinset_iff_getElem.mpr ⟨0, h0, rfl⟩
  have hinc_card : ∀ z : α, {f : E(G) | G.Inc f.1 z}.ncard = G.degree z := fun z ↦ by
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def,
      show G.incidenceSet z = Subtype.val '' {f : E(G) | G.Inc f.1 z} from by
        ext b; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Graph.mem_incidenceSet]
        exact ⟨fun h ↦ ⟨b, h.edge_mem, h, rfl⟩, fun ⟨_, _, h, rfl⟩ ↦ h⟩,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcd_y₀ : coloredDegree G ϕ y₀ + 1 = G.degree y₀ := by
    rw [coloredDegree_def, ← hinc_card y₀]
    rw [← Set.ncard_insert_of_notMem (by simp [he] : e ∉ {f : E(G) | (ϕ f).isSome ∧ G.Inc f.1 y₀})
      (Set.toFinite _)]
    congr 1; ext f; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun hfe ↦ hfe ▸ hy₀_link.inc_right) And.right,
      fun hf ↦ if hfe : f = e then Or.inl hfe else Or.inr ⟨huniq f hfe, hf⟩⟩
  have hcd_other : ∀ z ∈ multiFanVertexFinset F, z ≠ y₀ → coloredDegree G ϕ z = G.degree z := by
    intro z hz hzy₀; have hzx : z ≠ x := fun h ↦ notMem_multiFanVertexFinset hF.1 (h ▸ hz)
    rw [coloredDegree_def, ← hinc_card z]; congr 1; ext f
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]; intro hf
    exact huniq f fun hfe ↦ ((hfe ▸ hf).eq_or_eq_of_isLink hy₀_link).elim hzx hzy₀
  have hterm : ∀ z ∈ multiFanVertexFinset F,
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min k (G.degree z + maxMultiplicityAt G z) : ℤ) + (coloredDegree G ϕ z : ℤ)) =
      (((multiFanGraph G F).edgeMultiplicity x z : ℤ) -
        (min (k - G.degree z) (maxMultiplicityAt G z) : ℤ)) +
      (if z = y₀ then (-1 : ℤ) else 0) := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp hz
    have hdeg_le := maxIncidenceCount_le_iff_degree_le.mp hΔ _ (hF.1.2.2.2.1 i hi).right_mem
    by_cases hzy : (F[i]'hi).2 = y₀
    · rw [hzy] at hdeg_le ⊢; simp only [↓reduceIte]; omega
    · have hcd := hcd_other (F[i]'hi).2 hz hzy; simp only [hzy, ↓reduceIte, hcd]; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hsum
  have hite_sum : ∑ z ∈ multiFanVertexFinset F, (if z = y₀ then (-1 : ℤ) else 0) = -1 := by
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hy₀_mem h]
  omega

/-- Specialization of the Local Fan Inequality on a simple graph:
`1 ≤ ∑_{z ∈ V(F)} (d_ϕ(z) - min (k - 1) d(z))`. -/
theorem local_fan_inequality_of_simple [G.Simple] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hΔ : G.maxIncidenceCount ≤ k) (hϕ : IsProperLocalKColoring G k ϕ)
    (hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G k ϕ C)
    {e : E(G)} (he : ϕ e = none) {x : α} {F : List (E(G) × α)}
    (hF : IsMaximalMultiFan G k ϕ e x F) :
    (1 : ℤ) ≤ ∑ z ∈ multiFanVertexFinset F,
      ((coloredDegree G ϕ z : ℤ) - (min (k - 1) (G.degree z) : ℤ)) := by
  have hk2 : 2 ≤ k := two_le_of_no_improving_vizing_chain hΔ hϕ hno_imp he hF.1.inc_head
  refine (local_fan_inequality_sum hΔ hϕ hno_imp he hF).trans_eq
    (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hmult1 := edgeMultiplicity_multiFanGraph_eq_one_of_simple hF.1 hz
  obtain ⟨i, hi, rfl⟩ := mem_multiFanVertexFinset_iff_getElem.mp hz
  have hpi1 := maxMultiplicityAt_eq_one_of_simple (hF.1.2.2.2.1 i hi).inc_right
  rw [hmult1, hpi1]; omega

/-- Unconditional non-degenerate joint-hypothesis witness for `local_fan_inequality`,
`local_fan_inequality_of_two_le`, `local_fan_inequality_of_unique_uncolored`, and
`local_fan_inequality_of_simple` on `Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))`
at `k = 2`. -/
theorem exists_local_fan_inequality_witness :
    let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))
    ∃ (ϕ : E(G) → Option ℕ+) (e : E(G)) (x : Fin 3) (F : List (E(G) × Fin 3)),
      G.maxIncidenceCount ≤ 2 ∧ IsProperLocalKColoring G 2 ϕ ∧
      (∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G 2 ϕ C) ∧
      ϕ e = none ∧ (∀ f : E(G), f ≠ e → (ϕ f).isSome) ∧
      IsMaximalMultiFan G 2 ϕ e x F ∧ (multiFanVertexFinset F).card = 2 := by
  classical
  let G := Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3))
  have hSimp : G.Simple := inferInstanceAs (Graph.ofSimpleGraph _).Simple
  let e₀₁ : E(G) := ⟨s(0, 1), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  let e₀₂ : E(G) := ⟨s(0, 2), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  let e₁₂ : E(G) := ⟨s(1, 2), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  have hne01_02 : e₀₁ ≠ e₀₂ := fun h ↦ by simp [e₀₁, e₀₂] at h
  have hne01_12 : e₀₁ ≠ e₁₂ := fun h ↦ by simp [e₀₁, e₁₂] at h
  have hne02_12 : e₀₂ ≠ e₁₂ := fun h ↦ by simp [e₀₂, e₁₂] at h
  have hedge_cases : ∀ f : E(G), f = e₀₁ ∨ f = e₀₂ ∨ f = e₁₂ := by
    intro ⟨s, hf⟩
    rw [Graph.edgeSet_ofSimpleGraph] at hf
    induction s using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at hf
      have hFin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hFin a with rfl | rfl | rfl <;> rcases hFin b with rfl | rfl | rfl
      · exact False.elim (hf.ne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Subtype.ext Sym2.eq_swap)
      · exact False.elim (hf.ne rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
      · exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))
      · exact False.elim (hf.ne rfl)
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ by
    rw [Graph.degree_ofSimpleGraph]; fin_cases v <;> decide
  have hΔ : G.maxIncidenceCount ≤ 2 :=
    maxIncidenceCount_le_iff_degree_le.mpr fun v _ ↦ by rw [hdeg v]
  let ϕ : E(G) → Option ℕ+ := fun f ↦
    if f = e₀₁ then none else if f = e₀₂ then some 1 else some 2
  have hϕ_le : ∀ ⦃f : E(G)⦄ ⦃c : ℕ+⦄, ϕ f = some c → (c : ℕ) ≤ 2 := fun f c hfc ↦ by
    rcases hedge_cases f with rfl | rfl | rfl
    · simp [ϕ] at hfc
    · simp only [ϕ, hne01_02.symm, ↓reduceIte, Option.some.injEq] at hfc; subst hfc; decide
    · simp only [ϕ, hne01_12.symm, hne02_12.symm, ↓reduceIte, Option.some.injEq] at hfc
      subst hfc; decide
  have hϕ_proper : IsProperPartialColoring G ϕ := fun f₁ f₂ _ _ _ _ hc₁ hc₂ ↦ by
    rcases hedge_cases f₁ with rfl | rfl | rfl <;> rcases hedge_cases f₂ with rfl | rfl | rfl
    all_goals
      simp only [ϕ, hne01_02.symm, hne01_12.symm, hne02_12.symm, ↓reduceIte,
        reduceCtorEq, Option.some.injEq] at hc₁ hc₂
    all_goals
      first | rfl | (cases hc₁; done) | (cases hc₂; done) |
        exact absurd (congrArg PNat.val (hc₁.trans hc₂.symm)) (by decide)
  have hϕ_loc : IsLocalPartialColoring G ϕ := fun f c hfc ↦ by
    obtain ⟨u, _, huv⟩ := G.exists_isLink_of_mem_edgeSet f.2
    exact ⟨u, huv.inc_left, (hϕ_le hfc).trans (by rw [hdeg u]; omega)⟩
  have hϕ : IsProperLocalKColoring G 2 ϕ := ⟨hϕ_proper, hϕ_loc, hϕ_le⟩
  have hpot_eq : ∀ ψ : E(G) → Option ℕ+,
      potential G 2 ψ = ∑ v : Fin 3, (safeColors G 2 ψ v).card := fun ψ ↦ by
    rw [potential_def, tsum_fintype]
    exact Fintype.sum_bijective (fun x : V(G) ↦ x.1)
      ⟨Subtype.val_injective, fun v ↦ ⟨⟨v, by simp [G]⟩, rfl⟩⟩ _ _ fun _ ↦ rfl
  have hpot_ϕ_le : potential G 2 ϕ ≤ 2 := by
    rw [hpot_eq, Fin.sum_univ_three]
    have hsc_le (v : Fin 3) (S : Finset ℕ) (hS : S.card ≤ 1)
        (hsub : ∀ n ∈ safeColors G 2 ϕ v, n ∈ S) : (safeColors G 2 ϕ v).card ≤ 1 :=
      (Finset.card_le_card hsub).trans hS
    have hc0 : (safeColors G 2 ϕ 0).card ≤ 1 := hsc_le 0 {2} (by simp) fun n hn ↦ by
      obtain ⟨h1, hk, _, hmiss⟩ := mem_safeColors_iff.mp hn
      have hne := hmiss (e := e₀₂) (a :=
        1) (by dsimp [G, e₀₂]; rw [Graph.inc_ofSimpleGraph]; decide)
        (by simp [ϕ, hne01_02.symm])
      simp only [Finset.mem_singleton]; change (1 : ℕ) ≠ n at hne; omega
    have hc1 : (safeColors G 2 ϕ 1).card ≤ 1 := hsc_le 1 {1} (by simp) fun n hn ↦ by
      obtain ⟨h1, hk, _, hmiss⟩ := mem_safeColors_iff.mp hn
      have hne := hmiss (e := e₁₂) (a :=
        2) (by dsimp [G, e₁₂]; rw [Graph.inc_ofSimpleGraph]; decide)
        (by simp [ϕ, hne01_12.symm, hne02_12.symm])
      simp only [Finset.mem_singleton]; change (2 : ℕ) ≠ n at hne; omega
    have hc2 : (safeColors G 2 ϕ 2).card = 0 := Finset.card_eq_zero.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
        obtain ⟨h1, hk, _, hmiss⟩ := mem_safeColors_iff.mp hn
        have h1' := hmiss (e := e₀₂) (a :=
          1) (by dsimp [G, e₀₂]; rw [Graph.inc_ofSimpleGraph]; decide)
          (by simp [ϕ, hne01_02.symm])
        have h2' := hmiss (e := e₁₂) (a :=
          2) (by dsimp [G, e₁₂]; rw [Graph.inc_ofSimpleGraph]; decide)
          (by simp [ϕ, hne01_12.symm, hne02_12.symm])
        change (1 : ℕ) ≠ n at h1'; change (2 : ℕ) ≠ n at h2'; omega
    omega
  have hpot_ge : ∀ ψ : E(G) → Option ℕ+, IsProperLocalKColoring G 2 ψ → 2 ≤ potential G 2 ψ := by
    intro ψ hψ
    have hnone_ex : ∃ f : E(G), ψ f = none := by
      by_contra hnone; push Not at hnone
      obtain ⟨c₁, hc₁⟩ := Option.ne_none_iff_exists'.mp (hnone e₀₁)
      obtain ⟨c₂, hc₂⟩ := Option.ne_none_iff_exists'.mp (hnone e₀₂)
      obtain ⟨c₃, hc₃⟩ := Option.ne_none_iff_exists'.mp (hnone e₁₂)
      have hne12 : (c₁ : ℕ) ≠ (c₂ : ℕ) := fun h ↦ hne01_02 <| hψ.proper
        (by dsimp [G, e₀₁]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₀₁.1 0)
        (by dsimp [G, e₀₂]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₀₂.1 0)
        hc₁ (PNat.coe_injective h ▸ hc₂)
      have hne13 : (c₁ : ℕ) ≠ (c₃ : ℕ) := fun h ↦ hne01_12 <| hψ.proper
        (by dsimp [G, e₀₁]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₀₁.1 1)
        (by dsimp [G, e₁₂]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₁₂.1 1)
        hc₁ (PNat.coe_injective h ▸ hc₃)
      have hne23 : (c₂ : ℕ) ≠ (c₃ : ℕ) := fun h ↦ hne02_12 <| hψ.proper
        (by dsimp [G, e₀₂]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₀₂.1 2)
        (by dsimp [G, e₁₂]; rw [Graph.inc_ofSimpleGraph]; decide : G.Inc e₁₂.1 2)
        hc₂ (PNat.coe_injective h ▸ hc₃)
      have := c₁.pos; have := c₂.pos; have := c₃.pos
      have := hψ.le_of_eq_some hc₁; have := hψ.le_of_eq_some hc₂; have := hψ.le_of_eq_some hc₃
      omega
    obtain ⟨f, hf_none⟩ := hnone_ex
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet f.2
    have hsc : ∀ w : Fin 3, G.Inc f.1 w → 1 ≤ (safeColors G 2 ψ w).card := fun w hw ↦ by
      have hcd := coloredDegree_add_one_le_degree_of_none hw hf_none
      have hpig := min_le_card_safeColors_add_coloredDegree (G := G) 2 ψ w
      have hpi := maxMultiplicityAt_eq_one_of_simple hw
      rw [hdeg w, hpi] at hpig; rw [hdeg w] at hcd; omega
    have hsum_uv := Finset.sum_le_sum_of_subset (f := fun w : Fin 3 ↦ (safeColors G 2 ψ w).card)
      (Finset.subset_univ {u, v})
    rw [Finset.sum_pair huv.ne, ← hpot_eq ψ] at hsum_uv
    exact le_trans (Nat.add_le_add (hsc u huv.inc_left) (hsc v huv.inc_right)) hsum_uv
  have hno_imp : ∀ C, IsVizingChain G ϕ C → ¬ IsImprovingChain G 2 ϕ C := fun C _ himp ↦ by
    obtain ⟨ψ, hψ, _⟩ := exists_properLocal_potential_lt_of_isImprovingChain hϕ himp
    have := hpot_ge ψ hψ; omega
  let F : List (E(G) × Fin 3) := [(e₀₁, 1), (e₀₂, 2)]
  have hF_mf : IsMultiFan G 2 ϕ e₀₁ 0 F := by
    refine ⟨List.cons_ne_nil _ _, by simp [F, hne01_02], fun _ ↦ rfl, fun i hi ↦ ?_,
      fun i hi hpos ↦ ?_⟩
    · rcases (show i = 0 ∨ i = 1 by simp [F] at hi; omega) with rfl | rfl
      · dsimp [F, G, e₀₁]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
      · dsimp [F, G, e₀₂]; rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, by decide⟩
    · obtain rfl : i = 1 := by simp [F] at hi; omega
      refine ⟨0, Nat.one_pos, 1, by simp [F, ϕ, hne01_02.symm], ?_⟩
      change (1 : ℕ) ∈ safeColors G 2 ϕ 1
      refine mem_safeColors_iff.mpr ⟨le_rfl, by omega, by rw [hdeg 1]; omega, fun f a hf hfa ↦ ?_⟩
      rcases hedge_cases f with rfl | rfl | rfl
      · simp [ϕ] at hfa
      · have hnot : ¬ G.Inc e₀₂.1 1 := by dsimp [G, e₀₂]; rw [Graph.inc_ofSimpleGraph]; decide
        exact absurd hf hnot
      · have h2 : ϕ e₁₂ = some 2 := by simp [ϕ, hne01_12.symm, hne02_12.symm]
        rw [h2, Option.some.injEq] at hfa; rw [← hfa]; decide
  have hF_max : IsMaximalMultiFan G 2 ϕ e₀₁ 0 F := ⟨hF_mf, fun e' y' hF' ↦ by
    have hnd := hF'.2.1; have hinc' : G.Inc e'.1 0 := (hF'.2.2.2.1 2 (by simp [F])).inc_left
    rcases hedge_cases e' with rfl | rfl | rfl
    · simp [F] at hnd
    · simp [F] at hnd
    · have hnot : ¬ G.Inc e₁₂.1 0 := by dsimp [G, e₁₂]; rw [Graph.inc_ofSimpleGraph]; decide
      exact absurd hinc' hnot⟩
  have hF_card : (multiFanVertexFinset F).card = 2 := by
    have hV : multiFanVertexFinset F = {1, 2} := by
      ext z; simp only [mem_multiFanVertexFinset_iff, F, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨p, hp, hz⟩ ↦ hp.elim (fun h ↦ Or.inl (h ▸ hz).symm)
          (fun h ↦ Or.inr (h ▸ hz).symm),
        fun hz ↦ hz.elim (fun h ↦ ⟨(e₀₁, 1), Or.inl rfl, h.symm⟩)
          (fun h ↦ ⟨(e₀₂, 2), Or.inr rfl, h.symm⟩)⟩
    rw [hV]; decide
  refine ⟨ϕ, e₀₁, 0, F, hΔ, hϕ, hno_imp, by simp [ϕ], fun f hf ↦ ?_, hF_max, hF_card⟩
  rcases hedge_cases f with rfl | rfl | rfl
  · exact absurd rfl hf
  · simp [ϕ, hne01_02.symm]
  · simp [ϕ, hne01_12.symm, hne02_12.symm]

end LocalFanInequality

end Papers.arxiv_2306_04173
