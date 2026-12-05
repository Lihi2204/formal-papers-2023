module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkValidAux
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 (Forks): Valid-Copy Structural Claims 3–6 and Unbroken `E_v^a`

This module proves `fork_valid_claims` for Case 3 of Lemma `lem:TreeHardness`
(`arXiv:2301.01696`, Section 4.3, `main.tex:2096-2190`): in any valid (`¬ForkInvalid`) rainbow
`T`-copy `S` inside `quotientHost`,
- every colour class `V_{idx} ∩ S` is contained in `{z idx, xB idx}` (Claims 3–4),
- every `z idx` has degree `≥ 3` (Claim 5), so `{z idx}` are all `2N` even sources of `S`,
- every non-core ray of `sources[idx]` attaches in `S` to `z idx`,
- every ray of length `t < a` in `S` has an odd leaf (Claim 6), and
- every bridge `E_v^a` is a single unbroken even path of length `a` from `xB (2v+1)` to `xB (2v)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkValidClaims

private theorem mem_rayLeaves_iff_local {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} {ℓ : V} :
    ℓ ∈ rayLeaves G t ↔ ∃ s : V, ∃ p : G.Walk s ℓ, IsRay G t p := by
  classical simp [rayLeaves_def]

/-- **Claim 6 (short ray parity)**: every ray of length `1 ≤ t < a` in `S` has an ODD leaf. -/
private theorem fork_valid_short_odd_leaf {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite] [Fintype S.verts]
    (eIso : S.coe ≃g T.induced)
    (embOdd : {w : {v // v ∈ T.vertices} //
      w.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)} → S.verts)
    (hembOdd_val : ∀ w, (embOdd w).1.1 = 2 * w.1.1 + 1)
    (hembOdd_inj : Function.Injective embOdd)
    (hdeg_odd : ∀ w (hwn : w.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)),
      S.coe.degree (embOdd ⟨w, hwn⟩) = T.induced.degree w)
    (hodd_adj : ∀ (w₁ w₂ : {v // v ∈ T.vertices})
      (h1 : w₁.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB))
      (h2 : w₂.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)),
      T.induced.Adj w₁ w₂ → S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩))
    (z : Fin (2 * (2 * k * (2 * k))) → S.verts)
    (hz_ev : ∀ idx, (z idx).1.1 % 2 = 0)
    (hz_deg3 : ∀ idx, 3 ≤ S.coe.degree (z idx))
    (hcross_uniq : ∀ (idx : Fin (2 * (2 * k * (2 * k)))) (r₁ : {w // w ∈ T.vertices})
      (hr₁ : r₁.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB)),
      T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
      ∃! u : S.verts, u.1.1 % 2 = 0 ∧
        lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx.1 ∧
        S.coe.Adj u (embOdd ⟨r₁, hr₁⟩))
    (huniv_nonCore : ∀ (idx : Fin (2 * (2 * k * (2 * k)))) (r₁ : {w // w ∈ T.vertices}),
      r₁.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
      ∀ u : S.verts, u.1.1 % 2 = 0 →
        lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx.1 →
        (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx)
    (t : ℕ) (ht1 : 1 ≤ t) (hta : t < a) :
    ∀ ℓ ∈ rayLeaves S.coe t, ℓ.1.1 % 2 = 1 := by
  let N := 2 * k * (2 * k)
  let C := coreVerts (forkCoreMap k a b sources raysA raysB)
  have hk := hw.hk
  have hab := hw.hab
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hnot_ch_t : ∀ ℓT : {v // v ∈ T.vertices}, ℓT ∉ forkChosenLeaves hw t := by
    intro ℓT hmem; rw [forkChosenLeaves_def, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hlift_T : ∀ ℓT ∈ rayLeaves T.induced t, ∃ hℓnc : ℓT.1 ∉ C,
      embOdd ⟨ℓT, hℓnc⟩ ∈ (rayLeaves S.coe t).filter (fun u : S.verts => u.1.1 % 2 = 1) := by
    intro ℓT hℓT
    rw [mem_rayLeaves_iff_local] at hℓT
    rcases hℓT with ⟨sT, p, hp⟩
    have hlen_p : p.length = t := hp.1.2.1
    have htail_nc := fork_nonChosen_ray_tail_not_C hT hw hcross_src hp (hnot_ch_t ℓT)
    have hℓnc : ℓT.1 ∉ C := by
      have := htail_nc p.length (by omega) le_rfl; rwa [p.getVert_length] at this
    have hy0_ex : ∃ y₀ : S.verts, 3 ≤ S.coe.degree y₀ ∧
        S.coe.Adj y₀ (embOdd ⟨p.getVert 1, htail_nc 1 (by omega) (by omega)⟩) ∧
        ∀ d, (hd1 : 1 ≤ d) → (hdt : d ≤ t) →
          y₀ ≠ embOdd ⟨p.getVert d, htail_nc d hd1 (by omega)⟩ := by
      by_cases hsC : sT.1 ∈ C
      · have hs_src : sT.1 ∈ sources := (forkCoreVerts_deg_ge3_iff hT hw hsC).mp hp.2.1
        obtain ⟨idx, hidx, hs_eq⟩ := List.getElem_of_mem hs_src
        have hidx' : idx < 2 * N := by rw [← hw.hsrc_len]; exact hidx
        have hs_getD : sources.getD idx 0 = sT.1 := by
          rw [List.getD_eq_getElem sources 0 hidx]; exact hs_eq
        have hadj1 : T.toSimpleGraph.Adj (p.getVert 1).1 (sources.getD idx 0) := by
          rw [hs_getD]
          have h := p.adj_getVert_succ (i := 0) (by omega)
          rw [p.getVert_zero] at h; exact h.symm
        obtain ⟨u₀, ⟨hu₀_ev, hu₀_col, hu₀_adj⟩, _⟩ :=
          hcross_uniq ⟨idx, hidx'⟩ (p.getVert 1) (htail_nc 1 (by omega) (by omega)) hadj1
        have hu₀_eq : u₀ = z ⟨idx, hidx'⟩ := huniv_nonCore ⟨idx, hidx'⟩ (p.getVert 1)
          (htail_nc 1 (by omega) (by omega)) hadj1 u₀ hu₀_ev hu₀_col
          ⟨embOdd ⟨p.getVert 1, htail_nc 1 (by omega) (by omega)⟩, hembOdd_val _, hu₀_adj⟩
        subst hu₀_eq
        refine ⟨z ⟨idx, hidx'⟩, hz_deg3 ⟨idx, hidx'⟩, hu₀_adj, fun d _ _ h => ?_⟩
        have hz0 := hz_ev ⟨idx, hidx'⟩
        have hv := congrArg (fun q : S.verts => q.1.1) h
        rw [hembOdd_val] at hv; omega
      · refine ⟨embOdd ⟨sT, hsC⟩, by rw [hdeg_odd]; exact hp.2.1,
          hodd_adj _ _ _ _ (by
            have h := p.adj_getVert_succ (i := 0) (by omega); rwa [p.getVert_zero] at h),
          fun d hd1 hdt h => ?_⟩
        have hst : sT = p.getVert d := congrArg Subtype.val (hembOdd_inj h)
        have h0 : p.getVert 0 = p.getVert d := p.getVert_zero.trans hst
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le _),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at h0
        have := hp.1.1.support_nodup.getElem_inj_iff.mp h0; omega
    rcases hy0_ex with ⟨y₀, hy₀_deg, hy₀_adj, hy₀_ne⟩
    let f : Fin (t + 1) → S.verts := fun d =>
      if hd0 : d.1 = 0 then y₀
      else embOdd ⟨p.getVert d.1, htail_nc d.1 (by omega) (by omega)⟩
    have hf_inj : Function.Injective f := fun d₁ d₂ h => by
      dsimp only [f] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd h (hy₀_ne d₂.1 (by omega) (by omega))
      · exact absurd h.symm (hy₀_ne d₁.1 (by omega) (by omega))
      · have he : p.getVert d₁.1 = p.getVert d₂.1 := congrArg Subtype.val (hembOdd_inj h)
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he
        exact Fin.ext (hp.1.1.support_nodup.getElem_inj_iff.mp he)
    have hf_adj : ∀ d : Fin t, S.coe.Adj (f d.castSucc) (f d.succ) := fun d => by
      dsimp only [f]
      by_cases hd0 : d.1 = 0
      · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ,
          show ¬(0 + 1 = 0) by omega]
        exact hy₀_adj
      · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ,
          show ¬(d.1 + 1 = 0) by omega]
        exact hodd_adj _ _ _ _ (p.adj_getVert_succ (by omega))
    have hf0 : f 0 = y₀ := by dsimp only [f]; rfl
    have hft : f ⟨t, by omega⟩ = embOdd ⟨ℓT, hℓnc⟩ := by
      dsimp only [f]; simp only [show ¬(t = 0) by omega, ↓reduceDIte]
      have hpt : p.getVert t = ℓT := by rw [← hlen_p, p.getVert_length]
      exact congrArg embOdd (Subtype.ext hpt)
    let R : S.coe.Walk y₀ (embOdd ⟨ℓT, hℓnc⟩) := (walkOfPath f hf_adj).copy hf0 hft
    have hR_gv : ∀ d (hd : d ≤ t), R.getVert d = f ⟨d, by omega⟩ := fun d hd => by
      dsimp only [R]; rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj d hd]
    have hR_ray : IsRay S.coe t R := by
      have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (W : S.coe.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
        rintro _ _ _ _ rfl rfl W hW; exact hW
      have hRlen : R.length = t := by
        dsimp only [R]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
      refine ⟨⟨hcp hf0 hft _ (walkOfPath_isPath f hf_inj hf_adj), hRlen, ht1, by omega,
        by rw [hdeg_odd]; have := hp.2.2; omega, fun d hd0 hdL => ?_⟩, hy₀_deg,
        by rw [hdeg_odd]; exact hp.2.2⟩
      have hRd : R.getVert d = embOdd ⟨p.getVert d, htail_nc d (by omega) (by omega)⟩ := by
        rw [hR_gv d (by omega)]; dsimp only [f]; simp only [show ¬(d = 0) by omega, ↓reduceDIte]
      rw [hRd, hdeg_odd]; exact hp.1.2.2.2.2.2 d hd0 (by omega)
    refine ⟨hℓnc, Finset.mem_filter.mpr ⟨mem_rayLeaves_iff_local.mpr ⟨y₀, R, hR_ray⟩,
      by rw [hembOdd_val]; omega⟩⟩
  have hcard_le : (rayLeaves T.induced t).card ≤
      ((rayLeaves S.coe t).filter (fun u : S.verts => u.1.1 % 2 = 1)).card := by
    refine Finset.card_le_card_of_injOn (s := rayLeaves T.induced t)
      (t := (rayLeaves S.coe t).filter (fun u : S.verts => u.1.1 % 2 = 1))
      (fun ℓT => if h : ℓT ∈ rayLeaves T.induced t then
        embOdd ⟨ℓT, (hlift_T ℓT h).choose⟩ else z ⟨0, by omega⟩)
      (fun ℓT hℓT => by
        rw [Finset.mem_coe] at hℓT ⊢; simp only [hℓT, ↓reduceDIte]
        exact (hlift_T ℓT hℓT).choose_spec)
      (fun ℓ₁ h₁ ℓ₂ h₂ heq => by
        rw [Finset.mem_coe] at h₁ h₂
        simp only [h₁, h₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hembOdd_inj heq))
  have hcard_iso : (rayLeaves S.coe t).card = (rayLeaves T.induced t).card := by
    refine Finset.card_bij (fun ℓ _ => eIso ℓ) (fun ℓ hℓ => ?_)
      (fun _ _ _ _ h => eIso.injective h) (fun ℓT hℓT => ?_)
    · rw [mem_rayLeaves_iff_local] at hℓ ⊢
      rcases hℓ with ⟨s, R, hR⟩
      refine ⟨eIso s, R.map eIso.toHom, ?_⟩
      have hlen := SimpleGraph.Walk.length_map eIso.toHom R
      have hds : T.induced.degree (eIso s) = S.coe.degree s := eIso.degree_eq s
      have hdℓ : T.induced.degree (eIso ℓ) = S.coe.degree ℓ := eIso.degree_eq ℓ
      have hs3 : 3 ≤ S.coe.degree s := hR.2.1
      refine ⟨⟨hR.1.1.map eIso.injective, by rw [hlen]; exact hR.1.2.1, hR.1.2.2.1,
        by omega, by have := hR.2.2; omega, fun i hi0 hiL => by
          rw [SimpleGraph.Walk.getVert_map eIso.toHom R i]
          exact (eIso.degree_eq (R.getVert i)).trans (hR.1.2.2.2.2.2 i hi0 hiL)⟩,
        by simp only [IsSource_def]; omega, by have := hR.2.2; omega⟩
    · refine ⟨eIso.symm ℓT, ?_, eIso.apply_symm_apply ℓT⟩
      rw [mem_rayLeaves_iff_local] at hℓT ⊢
      rcases hℓT with ⟨sT, p, hp⟩
      refine ⟨eIso.symm sT, p.map eIso.symm.toHom, ?_⟩
      have hlen := SimpleGraph.Walk.length_map eIso.symm.toHom p
      have hds : S.coe.degree (eIso.symm sT) = T.induced.degree sT := eIso.symm.degree_eq sT
      have hdℓ : S.coe.degree (eIso.symm ℓT) = T.induced.degree ℓT := eIso.symm.degree_eq ℓT
      have hs3 : 3 ≤ T.induced.degree sT := hp.2.1
      refine ⟨⟨hp.1.1.map eIso.symm.injective, by rw [hlen]; exact hp.1.2.1, hp.1.2.2.1,
        by omega, by have := hp.2.2; omega, fun i hi0 hiL => by
          rw [SimpleGraph.Walk.getVert_map eIso.symm.toHom p i]
          exact (eIso.symm.degree_eq (p.getVert i)).trans (hp.1.2.2.2.2.2 i hi0 hiL)⟩,
        by simp only [IsSource_def]; omega, by have := hp.2.2; omega⟩
  have heq_filt := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset (fun u : S.verts => u.1.1 % 2 = 1) (rayLeaves S.coe t)) (by omega)
  intro ℓ hℓ
  rw [← heq_filt] at hℓ
  exact (Finset.mem_filter.mp hℓ).2

/-- Core of `fork_valid_claims`, parameterized abstractly over `S.coe.LocallyFinite` and
`Fintype S.verts`. -/
private theorem fork_valid_claims_aux {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {instLF instLF1 instLF2 instLF3 instLF4 : S.coe.LocallyFinite}
    {instFT : Fintype S.verts}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hValid : ¬ForkInvalid hT hw S)
    (hRb : have : S.coe.LocallyFinite := instLF1
      let N := 2 * k * (2 * k)
      let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
      (∃ (uM leafM : Fin N → S.verts),
        (∀ v, (uM v).1.1 % 2 = 0 ∧ col (uM v) = forkV1 v.1 ∧ 3 ≤ S.coe.degree (uM v) ∧
          (leafM v).1.1 % 2 = 0 ∧ col (leafM v) = forkMid k a b 1 v.1 ∧
          S.coe.degree (leafM v) = 1) ∧
        Function.Injective leafM ∧
        ∀ v, ∃ R : S.coe.Walk (uM v) (leafM v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
      (∃ (uL leafL : Fin N → S.verts),
        (∀ v, (uL v).1.1 % 2 = 0 ∧ col (uL v) = forkV2 v.1 ∧ 3 ≤ S.coe.degree (uL v) ∧
          (leafL v).1.1 % 2 = 0 ∧ col (leafL v) = forkMid k a b 2 v.1 ∧
          S.coe.degree (leafL v) = 1) ∧
        Function.Injective leafL ∧
        ∀ v, ∃ R : S.coe.Walk (uL v) (leafL v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV2 v.1
              else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1)))
    (hRa : have : S.coe.LocallyFinite := instLF2
      let N := 2 * k * (2 * k)
      let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
      ∃ (uS leafS : Fin N → S.verts),
        (∀ v, (uS v).1.1 % 2 = 0 ∧ col (uS v) = forkV1 v.1 ∧ 3 ≤ S.coe.degree (uS v) ∧
          (leafS v).1.1 % 2 = 0 ∧ col (leafS v) = forkMid k a b 0 v.1 ∧
          S.coe.degree (leafS v) = 1) ∧
        Function.Injective leafS ∧
        ∀ v, ∃ R : S.coe.Walk (uS v) (leafS v), IsRay S.coe a R ∧
          ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1))
    (hgt_a : have : S.coe.LocallyFinite := instLF3
      ∀ t > a,
      (∀ (u v : S.verts) (q : S.coe.Walk u v),
        IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) ∧
      (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
        ((∃ i ≤ q.length, (q.getVert i).1.1 % 2 = 1) ∨
          (∃ z ∈ q.support, z.1.1 % 2 = 0 ∧
            ∃ v < 2 * k * (2 * k),
              (∃ j, 1 ≤ j ∧ j < a ∧
                lookupCol x.host x.colList (z.1.1 / 2) = forkSInt k a v j) ∨
              lookupCol x.host x.colList (z.1.1 / 2) = forkMid k a b 0 v)) →
        IsExternalS q ∧ ℓ.1.1 % 2 = 1))
    (hcard_src : have : Fintype S.verts := instFT
      have : S.coe.LocallyFinite := instLF4
      ((Finset.univ : Finset S.verts).filter
        (fun u => u.1.1 % 2 = 0 ∧ 3 ≤ S.coe.degree u)).card = 2 * (2 * k * (2 * k))) :
    have : S.coe.LocallyFinite := instLF
    let N := 2 * k * (2 * k)
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (z xB : Fin (2 * N) → S.verts) (leafS leafM leafL : Fin N → S.verts),
      (∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
        3 ≤ S.coe.degree (z idx) ∧
        ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx.1 idx.2).1 + 1 ∧
          S.coe.Adj (z idx) hp) ∧
      (∀ u : S.verts, u.1.1 % 2 = 0 → (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx)) ∧
      (∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 ∧
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          u = z idx ∨ u = xB idx) ∧
      Function.Injective leafS ∧ Function.Injective leafM ∧ Function.Injective leafL ∧
      (∀ v : Fin N,
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafS v), IsRay S.coe a R ∧
          ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafM v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1 + 1, by omega⟩) (leafL v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV2 v.1
              else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1))) ∧
      (∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}), r₁.1 ∉ C →
        T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx) ∧
      (∀ v : Fin N,
        ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
          W.IsPath ∧ W.length = a ∧
          (∀ d ≤ a, (W.getVert d).1.1 % 2 = 0 ∧
            col (W.getVert d) = (if d = 0 then forkV2 v.1
              else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) := by
  let _ : S.coe.LocallyFinite := instLF
  let _ : Fintype S.verts := instFT
  cases Subsingleton.elim instLF1 instLF
  cases Subsingleton.elim instLF2 instLF
  cases Subsingleton.elim instLF3 instLF
  cases Subsingleton.elim instLF4 instLF
  let N := 2 * k * (2 * k)
  let Q := forkQ k a b
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hsrcCol_inj : ∀ {i₁ i₂ : ℕ}, forkSourceColor i₁ = forkSourceColor i₂ → i₁ = i₂ := by
    intro i₁ i₂ h
    simp only [forkSourceColor_def] at h
    split_ifs at h with h1 h2 h2
    all_goals try simp only [forkV1_def] at h
    all_goals try simp only [forkV2_def] at h
    all_goals omega
  obtain ⟨eIso⟩ := hIso
  have hS_tree : S.coe.IsTree := iso_isTree eIso hT
  have hS_src : ∃ w : S.verts, 3 ≤ S.coe.degree w := by
    have hs0 := forkSource_mem_T hw (by omega : 0 < 2 * N)
    have hm0 : sources.getD 0 0 ∈ sources := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _
    refine ⟨eIso.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
    have hd := eIso.degree_eq (eIso.symm ⟨sources.getD 0 0, hs0⟩)
    rw [eIso.apply_symm_apply] at hd; rw [← hd]; exact (hw.hsrc_fork _ hm0).2.2.1
  obtain ⟨⟨uM, leafM, hM_sp, hM_inj, hM_ray⟩, ⟨uL, leafL, hL_sp, hL_inj, hL_ray⟩⟩ := hRb
  obtain ⟨uS, leafS, hS_sp, hS_inj, hS_ray⟩ := hRa
  obtain ⟨embOdd, hembOdd_val, hembOdd_inj, hdeg_odd, hodd_adj⟩ :=
    fork_valid_odd_emb hT hw hspec hcross_src ⟨eIso⟩ hRain
  -- Cross-edge target helper: for any `r₁ ∉ C` adjacent in `T` to `sources[idx]`, there is a
  -- UNIQUE even vertex of colour `forkSourceColor idx` adjacent in `S` to `embOdd r₁`.
  have hcross_uniq : ∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}) (hr₁ : r₁.1 ∉ C),
      T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
      ∃! u : S.verts, u.1.1 % 2 = 0 ∧ col u = forkSourceColor idx.1 ∧
        S.coe.Adj u (embOdd ⟨r₁, hr₁⟩) := by
    intro idx r₁ hr₁ hadjT
    have hsC := forkSource_mem_C hw idx.2
    have hsp := rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain r₁.2 hr₁ hsC hadjT
    let g := rainbow_crossTarget hspec ⟨eIso⟩ hRain r₁.2 hr₁ hsC hadjT
    let u₀ : S.verts := ⟨⟨2 * g.1, hsp.2.choose_spec.choose⟩,
      S.edge_vert hsp.2.choose_spec.choose_spec.symm⟩
    have hu₀_adj : S.coe.Adj u₀ (embOdd ⟨r₁, hr₁⟩) := by
      have hp : (⟨2 * r₁.1 + 1, hsp.2.choose⟩ : {z // z ∈ _}) = (embOdd ⟨r₁, hr₁⟩).1 :=
        Subtype.ext (hembOdd_val ⟨r₁, hr₁⟩).symm
      have h := hsp.2.choose_spec.choose_spec.symm
      change S.Adj u₀.1 (embOdd ⟨r₁, hr₁⟩).1
      rw [← hp]; exact h
    have hu₀_col : col u₀ = forkSourceColor idx.1 := by
      dsimp only [col, u₀]
      rw [Nat.mul_div_right g.1 (by omega), hsp.1, forkSource_coreVal hw hspec idx.2]
    refine ⟨u₀, ⟨by dsimp only [u₀]; omega, hu₀_col, hu₀_adj⟩, fun u hu => ?_⟩
    rcases (quotientHost_mem_vertices_iff u.1.1).mp u.1.2 with ⟨g', hg'V, hg'eq⟩ | ⟨_, _, _, hodd⟩
    · obtain ⟨_, _, hg₀_uniq⟩ :=
        quotientRainbow_unique_crossEdge hspec ⟨eIso⟩ hRain r₁.2 hr₁ hsC hadjT
      have huniq_g := hg₀_uniq ⟨g', hg'V⟩ ⟨by
          have hc := hu.2.1; dsimp only [col] at hc
          rw [hg'eq, Nat.mul_div_right g' (by omega)] at hc
          rw [hc, ← forkSource_coreVal hw hspec idx.2],
          ⟨by rw [← hembOdd_val ⟨r₁, hr₁⟩]; exact (embOdd ⟨r₁, hr₁⟩).1.2,
           by rw [← hg'eq]; exact u.1.2, by
            have hr1_eq : (⟨2 * r₁.1 + 1, by
                rw [← hembOdd_val ⟨r₁, hr₁⟩]; exact (embOdd ⟨r₁, hr₁⟩).1.2⟩ : {z // z ∈ _}) =
                (embOdd ⟨r₁, hr₁⟩).1 := Subtype.ext (hembOdd_val ⟨r₁, hr₁⟩).symm
            have hu1 : (⟨2 * g', by rw [← hg'eq]; exact u.1.2⟩ : {z // z ∈ _}) = u.1 :=
              Subtype.ext hg'eq.symm
            rw [hr1_eq, hu1]; exact hu.2.2.symm⟩⟩
      have huniq_g0 := hg₀_uniq g hsp
      have hgg : g' = g.1 := congrArg Subtype.val (huniq_g.trans huniq_g0.symm)
      exact Subtype.ext (Subtype.ext (by dsimp only [u₀]; omega))
    · have := hu.1; omega
  let z : Fin (2 * N) → S.verts := fun idx =>
    (hcross_uniq idx (forkParent hT hw idx.1 idx.2) (forkParent_not_mem_C hT hw idx.2)
      (forkParent_spec hT hw idx.2).1.symm).choose
  have hz_sp : ∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
      S.coe.Adj (z idx) (embOdd ⟨forkParent hT hw idx.1 idx.2,
        forkParent_not_mem_C hT hw idx.2⟩) := fun idx =>
    (hcross_uniq idx (forkParent hT hw idx.1 idx.2) (forkParent_not_mem_C hT hw idx.2)
      (forkParent_spec hT hw idx.2).1.symm).choose_spec.1
  have hB_chain : ∀ v : Fin N, _ :=
    fun v => fork_valid_B_chain hT hw hspec hcross_src hx hpat ⟨eIso⟩ hRain v
  let uB (v : Fin N) : Fin a → S.verts := (hB_chain v).choose
  let vB (v : Fin N) : Fin a → S.verts := (hB_chain v).choose_spec.choose
  let xB : Fin (2 * N) → S.verts := fun idx =>
    if idx.1 % 2 = 0 then vB ⟨idx.1 / 2, by omega⟩ ⟨a - 1, by omega⟩
    else uB ⟨idx.1 / 2, by omega⟩ ⟨0, by omega⟩
  have hxB_sp : ∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 :=
    fun idx => by
      dsimp only [xB]; simp only [forkSourceColor_def]
      split_ifs with hev
      · have hsp := (hB_chain ⟨idx.1 / 2, by omega⟩).choose_spec.choose_spec.1 ⟨a - 1, by omega⟩
        refine ⟨hsp.2.1, ?_⟩
        have hc := hsp.2.2.2.1
        simp only [Fin.val_succ, show a - 1 + 1 = a by omega, show a ≠ 0 by omega,
          lt_irrefl, ↓reduceIte] at hc
        exact hc
      · have hsp := (hB_chain ⟨idx.1 / 2, by omega⟩).choose_spec.choose_spec.1 ⟨0, by omega⟩
        refine ⟨hsp.1, ?_⟩
        have hc := hsp.2.2.1
        simp only [Fin.val_castSucc, ↓reduceIte] at hc
        exact hc
  have hB_end_uniq : ∀ (v : Fin N) (u w : S.verts), u.1.1 % 2 = 0 → w.1.1 % 2 = 0 →
      S.coe.Adj u w →
      ((col u = forkV1 v.1 ∧ col w = (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) →
          u = xB ⟨2 * v.1, by omega⟩) ∧
       (col u = forkV2 v.1 ∧ col w = (if a = 1 then forkV1 v.1 else forkBInt k a b v.1 1) →
          u = xB ⟨2 * v.1 + 1, by omega⟩)) := by
    intro v u w hue hwe huw
    have hq_adj_uw : Q.toSimpleGraph.Adj (col u) (col w) := by
      rcases fork_even_adj_char hw hspec hcross_src hx hpat hue huw with
        ⟨_, _, _, hq⟩ | ⟨hwo, _⟩
      · exact hq
      · omega
    constructor
    · rintro ⟨hcu, hcw⟩
      have hsp := (hB_chain v).choose_spec.choose_spec.1 ⟨a - 1, by omega⟩
      have hcol_vB : col (vB v ⟨a - 1, by omega⟩) = forkV1 v.1 := by
        have hc := hsp.2.2.2.1
        simp only [Fin.val_succ, show a - 1 + 1 = a by omega, show a ≠ 0 by omega,
          lt_irrefl, ↓reduceIte] at hc; exact hc
      have hcol_uB : col (uB v ⟨a - 1, by omega⟩) =
          (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) := by
        have hc := hsp.2.2.1
        by_cases ha1 : a = 1
        · simp only [ha1, Fin.val_castSucc, Nat.sub_self, ↓reduceIte] at hc ⊢; exact hc
        · simp only [ha1, Fin.val_castSucc, show a - 1 ≠ 0 by omega, show a - 1 < a by omega,
            ↓reduceIte] at hc ⊢; exact hc
      have hqadj : Q.toSimpleGraph.Adj (forkV1 v.1)
          (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) := hcu ▸ hcw ▸ hq_adj_uw
      have hq1m : forkV1 v.1 ∈ Q.vertices :=
        (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inl rfl⟩)
      have hq2m : (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) ∈ Q.vertices := by
        split_ifs with ha1
        · exact (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inr rfl⟩)
        · exact (forkQ_mem_vertices_iff hk).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨v.1, v.2, a - 1, by omega, by omega, rfl⟩))))
      obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1m hq2m hqadj
      have h1 := huniq (u, w) ⟨hue, hwe, hcu, hcw, huw⟩
      have h2 := huniq (vB v ⟨a - 1, by omega⟩, uB v ⟨a - 1, by omega⟩)
        ⟨hsp.2.1, hsp.1, hcol_vB, hcol_uB, hsp.2.2.2.2.symm⟩
      have heq := congrArg Prod.fst (h1.trans h2.symm)
      have hx_eq : xB ⟨2 * v.1, by omega⟩ = vB v ⟨a - 1, by omega⟩ := by
        dsimp only [xB]; simp only [Nat.mul_mod_right, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      exact heq.trans hx_eq.symm
    · rintro ⟨hcu, hcw⟩
      have hsp := (hB_chain v).choose_spec.choose_spec.1 ⟨0, by omega⟩
      have hcol_uB : col (uB v ⟨0, by omega⟩) = forkV2 v.1 := by
        have hc := hsp.2.2.1; simp only [Fin.val_castSucc, ↓reduceIte] at hc; exact hc
      have hcol_vB : col (vB v ⟨0, by omega⟩) =
          (if a = 1 then forkV1 v.1 else forkBInt k a b v.1 1) := by
        have hc := hsp.2.2.2.1
        by_cases ha1 : a = 1
        · simp only [ha1, Fin.val_succ, show ¬(0 + 1 = 0) by omega, lt_irrefl, ↓reduceIte] at hc ⊢
          exact hc
        · simp only [ha1, Fin.val_succ, show ¬(0 + 1 = 0) by omega, show 0 + 1 < a by omega,
            ↓reduceIte] at hc ⊢; exact hc
      have hqadj : Q.toSimpleGraph.Adj (forkV2 v.1)
          (if a = 1 then forkV1 v.1 else forkBInt k a b v.1 1) := hcu ▸ hcw ▸ hq_adj_uw
      have hq1m : forkV2 v.1 ∈ Q.vertices :=
        (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inr rfl⟩)
      have hq2m : (if a = 1 then forkV1 v.1 else forkBInt k a b v.1 1) ∈ Q.vertices := by
        split_ifs with ha1
        · exact (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inl rfl⟩)
        · exact (forkQ_mem_vertices_iff hk).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨v.1, v.2, 1, le_rfl, by omega, rfl⟩))))
      obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1m hq2m hqadj
      have h1 := huniq (u, w) ⟨hue, hwe, hcu, hcw, huw⟩
      have h2 := huniq (uB v ⟨0, by omega⟩, vB v ⟨0, by omega⟩)
        ⟨hsp.1, hsp.2.1, hcol_uB, hcol_vB, hsp.2.2.2.2⟩
      have heq := congrArg Prod.fst (h1.trans h2.symm)
      have hx_eq : xB ⟨2 * v.1 + 1, by omega⟩ = uB v ⟨0, by omega⟩ := by
        dsimp only [xB]; simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      exact heq.trans hx_eq.symm
  have hray_edge_uniq : ∀ {u₀ ℓ₀ : S.verts} {len : ℕ} (hlen : 1 ≤ len) (R : S.coe.Walk u₀ ℓ₀),
      IsRay S.coe len R →
      (∀ d, d ≤ len → (R.getVert d).1.1 % 2 = 0) →
      ∀ (u w : S.verts), u.1.1 % 2 = 0 → w.1.1 % 2 = 0 → S.coe.Adj u w →
        col u = col u₀ → col w = col (R.getVert 1) → u = u₀ ∧ w = R.getVert 1 := by
    intro u₀ ℓ₀ len hlen R hR hRev u w hue hwe huw hcu hcw
    rcases fork_even_adj_char hw hspec hcross_src hx hpat hue huw with
      ⟨_, hq1, hq2, hqadj⟩ | ⟨hwo, _⟩
    · obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
      have h1 := huniq (u, w) ⟨hue, hwe, rfl, rfl, huw⟩
      have h0_eq : R.getVert 0 = u₀ := R.getVert_zero
      have h01_adj : S.coe.Adj u₀ (R.getVert 1) := by
        have := R.adj_getVert_succ (i := 0) (by have := hR.1.2.1; omega)
        rwa [h0_eq] at this
      have h2 := huniq (u₀, R.getVert 1)
        ⟨by dsimp only; rw [← h0_eq]; exact hRev 0 (Nat.zero_le _),
          hRev 1 hlen, hcu.symm, hcw.symm, h01_adj⟩
      exact Prod.mk.inj (h1.trans h2.symm)
    · omega
  -- **Claims 3–4 super-lemma**: `V_{idx} ∩ S ⊆ {z idx, xB idx}` unconditionally!
  have hclass_sub : ∀ (idx : Fin (2 * N)) (y : S.verts),
      y.1.1 % 2 = 0 → col y = forkSourceColor idx.1 → y = z idx ∨ y = xB idx := by
    intro idx y hy_ev hy_col
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hne_z, hne_xB⟩
    let p_v : S.verts := embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩
    have hpv_odd : p_v.1.1 % 2 = 1 := by
      dsimp only [p_v]; rw [hembOdd_val]; omega
    have hy_ne_pv : y ≠ p_v := fun h => by
      have := congrArg (fun u : S.verts => u.1.1) h; omega
    let P := hS_tree.uniquePath y p_v
    have hP_len : 1 ≤ P.length := by
      by_contra h0
      have h0' : P.length = 0 := by omega
      exact hy_ne_pv (SimpleGraph.Walk.eq_of_length_eq_zero h0')
    let w := P.getVert 1
    have hyw : S.coe.Adj y w := by
      have h := P.adj_getVert_succ (i := 0) (by omega)
      rwa [P.getVert_zero] at h
    rcases fork_even_adj_char hw hspec hcross_src hx hpat hy_ev hyw with
      ⟨hw_ev, _, _, hqadj⟩ | ⟨hw_odd, idx', hidx', hcu', hwT, hwNC, hadjT⟩
    · have hev_ray_contra : ∀ {u₀ ℓ₀ : S.verts} {len : ℕ} (hlen : 1 ≤ len) (R : S.coe.Walk u₀ ℓ₀),
          IsRay S.coe len R → (∀ d, d ≤ len → (R.getVert d).1.1 % 2 = 0) →
          col y = col u₀ → col w = col (R.getVert 1) → False := by
        intro u₀ ℓ₀ len hlen R hR hRev hcy hcw
        obtain ⟨hyu, hww⟩ := hray_edge_uniq hlen R hR hRev y w hy_ev hw_ev hyw hcy hcw
        subst hyu
        have hlen_R : R.length = len := hR.1.2.1
        exact tree_uniquePath_getVert_one_ne_of_ray hS_tree R hR.1.1 (by omega)
          (fun d h0 hL => hR.1.2.2.2.2.2 d h0 (by omega)) hR.2.2 hy_ne_pv.symm
          (fun d _ hdL heq => by
            have := hRev d (by omega); rw [← heq] at this; omega) hww
      let v : Fin N := ⟨idx.1 / 2, by omega⟩
      by_cases hev : idx.1 % 2 = 0
      · have hidx_eq : idx = ⟨2 * v.1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
        have hcol_y : col y = forkV1 v.1 := by
          rw [hy_col]; simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; rfl
        change Q.toSimpleGraph.Adj (col y) (col w) at hqadj
        rw [hcol_y] at hqadj
        rcases forkQ_adj_forkV1 ha hb v.2 hqadj with hqS | hqM | hqB
        · obtain ⟨RS, hRS, hRScol⟩ := hS_ray v
          have hc0 : col (uS v) = forkV1 v.1 := (hS_sp v).2.1
          have hc1 : col (RS.getVert 1) = (if a = 1 then forkMid k a b 0 v.1
              else forkSInt k a v.1 1) := by
            have := (hRScol 1 ha).2
            by_cases ha1 : a = 1
            · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
            · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
              exact this
          exact hev_ray_contra ha RS hRS (fun d hd => (hRScol d hd).1)
            (hcol_y.trans hc0.symm) (hqS.trans hc1.symm)
        · obtain ⟨RM, hRM, hRMcol⟩ := hM_ray v
          have hc0 : col (uM v) = forkV1 v.1 := (hM_sp v).2.1
          have hc1 : col (RM.getVert 1) = (if b = 1 then forkMid k a b 1 v.1
              else forkMInt k a b v.1 1) := by
            have := (hRMcol 1 hb).2
            by_cases hb1 : b = 1
            · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
            · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
              exact this
          exact hev_ray_contra hb RM hRM (fun d hd => (hRMcol d hd).1)
            (hcol_y.trans hc0.symm) (hqM.trans hc1.symm)
        · exact hne_xB (hidx_eq ▸ (hB_end_uniq v y w hy_ev hw_ev hyw).1 ⟨hcol_y, hqB⟩)
      · have hidx_eq : idx = ⟨2 * v.1 + 1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
        have hcol_y : col y = forkV2 v.1 := by
          rw [hy_col]; simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; rfl
        change Q.toSimpleGraph.Adj (col y) (col w) at hqadj
        rw [hcol_y] at hqadj
        rcases forkQ_adj_forkV2 ha hb v.2 hqadj with hqB | hqL
        · exact hne_xB (hidx_eq ▸ (hB_end_uniq v y w hy_ev hw_ev hyw).2 ⟨hcol_y, hqB⟩)
        · obtain ⟨RL, hRL, hRLcol⟩ := hL_ray v
          have hc0 : col (uL v) = forkV2 v.1 := (hL_sp v).2.1
          have hc1 : col (RL.getVert 1) = (if b = 1 then forkMid k a b 2 v.1
              else forkLInt k a b v.1 1) := by
            have := (hRLcol 1 hb).2
            by_cases hb1 : b = 1
            · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
            · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
              exact this
          exact hev_ray_contra hb RL hRL (fun d hd => (hRLcol d hd).1)
            (hcol_y.trans hc0.symm) (hqL.trans hc1.symm)
    · have hidx_eq : idx' = idx.1 := hsrcCol_inj (hcu'.symm.trans hy_col)
      subst hidx_eq
      let r₁ : {u // u ∈ T.vertices} := ⟨w.1.1 / 2, hwT⟩
      have hw_eq : w = embOdd ⟨r₁, hwNC⟩ :=
        Subtype.ext (Subtype.ext (by rw [hembOdd_val]; dsimp only [r₁]; omega))
      have hr1_ne_par : r₁ ≠ forkParent hT hw idx.1 idx.2 := by
        intro heq
        have huniq := (hcross_uniq idx (forkParent hT hw idx.1 idx.2)
          (forkParent_not_mem_C hT hw idx.2) (forkParent_spec hT hw idx.2).1.symm).choose_spec.2
        have h1 := huniq y ⟨hy_ev, hy_col, by
          have : embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩ = w :=
            (congrArg embOdd (Subtype.ext heq.symm)).trans hw_eq.symm
          rwa [this]⟩
        exact hne_z h1
      have hrayN : IsRayNbr T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ r₁ := by
        by_contra hnot
        have huniq1 := (forkParent_exists_unique hT hw idx.2).choose_spec.2 r₁ ⟨hadjT.symm, hnot⟩
        have huniq2 := (forkParent_exists_unique hT hw idx.2).choose_spec.2
          (forkParent hT hw idx.1 idx.2) (forkParent_spec hT hw idx.2)
        exact hr1_ne_par (huniq1.trans huniq2.symm)
      obtain ⟨m, ℓ, hℓ, R, hm1, hRp, hRlen, hR1, hRodd, hRdeg2, hRleaf⟩ :=
        fork_valid_lift_nonCore_ray hT hw hcross_src embOdd hembOdd_val hembOdd_inj hdeg_odd
          hodd_adj idx r₁ hwNC hrayN y hy_ev (hw_eq ▸ hyw)
      exact tree_uniquePath_getVert_one_ne_of_ray hS_tree R hRp (by omega)
        (fun d hd0 hdL => hRdeg2 d hd0 (by omega)) hRleaf hy_ne_pv.symm
        (fun d hd1 hdL heq => by
          obtain ⟨u', hu', hRd, hne_par⟩ := hRodd d hd1 (by omega)
          rw [hRd] at heq
          exact hne_par (congrArg Subtype.val (hembOdd_inj heq)).symm)
        (hw_eq.trans hR1.symm)
  -- **Claim 5**: `3 ≤ S.coe.degree (z idx)` for every `idx : Fin (2 * N)` (via `¬ForkInvalid`)!
  have hz_deg3 : ∀ idx : Fin (2 * N), 3 ≤ S.coe.degree (z idx) := by
    intro idx
    by_contra hlt
    have hlt3 : S.coe.degree (z idx) < 3 := by omega
    let v : Fin N := ⟨idx.1 / 2, by omega⟩
    have huR_ex : ∃ uR : S.verts, uR.1.1 % 2 = 0 ∧ col uR = forkSourceColor idx.1 ∧
        3 ≤ S.coe.degree uR := by
      by_cases hev : idx.1 % 2 = 0
      · refine ⟨uM v, (hM_sp v).1, ?_, (hM_sp v).2.2.1⟩
        simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; exact (hM_sp v).2.1
      · refine ⟨uL v, (hL_sp v).1, ?_, (hL_sp v).2.2.1⟩
        simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; exact (hL_sp v).2.1
    rcases huR_ex with ⟨uR, huR_ev, huR_col, huR_deg3⟩
    have huR_ne_z : uR ≠ z idx := fun h => by rw [h] at huR_deg3; omega
    have huR_eq_xB : uR = xB idx := (hclass_sub idx uR huR_ev huR_col).resolve_left huR_ne_z
    have hz_ne_xB : z idx ≠ xB idx := by rw [← huR_eq_xB]; exact huR_ne_z.symm
    have hcard2 : ((Finset.univ : Finset S.verts).filter (fun u =>
        u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx.1)).card =
        2 := by
      have heq_f : (Finset.univ : Finset S.verts).filter (fun u =>
          u.1.1 % 2 = 0 ∧ lookupCol x.host x.colList (u.1.1 / 2) = forkSourceColor idx.1) =
          {z idx, xB idx} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hue, huc⟩; exact hclass_sub idx u hue huc
        · rintro (rfl | rfl)
          · exact ⟨(hz_sp idx).1, (hz_sp idx).2.1⟩
          · exact hxB_sp idx
      rw [heq_f, Finset.card_pair hz_ne_xB]
    have hall_odd : ∀ w : S.verts, S.coe.Adj (z idx) w → w.1.1 % 2 = 1 := by
      intro w hzw
      rcases fork_even_adj_char hw hspec hcross_src hx hpat (hz_sp idx).1 hzw with
        ⟨hw_ev, _, _, hqadj⟩ | ⟨hw_odd, _⟩
      · exfalso
        by_cases hev : idx.1 % 2 = 0
        · have hidx_eq : idx = ⟨2 * v.1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
          have hcz : col (z idx) = forkV1 v.1 := by
            rw [(hz_sp idx).2.1]; simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; rfl
          change Q.toSimpleGraph.Adj (col (z idx)) (col w) at hqadj
          rw [hcz] at hqadj
          rcases forkQ_adj_forkV1 ha hb v.2 hqadj with hqS | hqM | hqB
          · obtain ⟨RS, hRS, hRScol⟩ := hS_ray v
            have hc1 : col (RS.getVert 1) = (if a = 1 then forkMid k a b 0 v.1
                else forkSInt k a v.1 1) := by
              have := (hRScol 1 ha).2
              by_cases ha1 : a = 1
              · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
                exact this
            have hz_eq := (hray_edge_uniq ha RS hRS (fun d hd => (hRScol d hd).1)
              (z idx) w (hz_sp idx).1 hw_ev hzw (hcz.trans (hS_sp v).2.1.symm)
              (hqS.trans hc1.symm)).1
            have := (hS_sp v).2.2.1; rw [← hz_eq] at this; omega
          · obtain ⟨RM, hRM, hRMcol⟩ := hM_ray v
            have hc1 : col (RM.getVert 1) = (if b = 1 then forkMid k a b 1 v.1
                else forkMInt k a b v.1 1) := by
              have := (hRMcol 1 hb).2
              by_cases hb1 : b = 1
              · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
                exact this
            have hz_eq := (hray_edge_uniq hb RM hRM (fun d hd => (hRMcol d hd).1)
              (z idx) w (hz_sp idx).1 hw_ev hzw (hcz.trans (hM_sp v).2.1.symm)
              (hqM.trans hc1.symm)).1
            have := (hM_sp v).2.2.1; rw [← hz_eq] at this; omega
          · exact hz_ne_xB (hidx_eq ▸ (hB_end_uniq v (z idx) w (hz_sp idx).1 hw_ev hzw).1
              ⟨hcz, hqB⟩)
        · have hidx_eq : idx = ⟨2 * v.1 + 1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
          have hcz : col (z idx) = forkV2 v.1 := by
            rw [(hz_sp idx).2.1]; simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; rfl
          change Q.toSimpleGraph.Adj (col (z idx)) (col w) at hqadj
          rw [hcz] at hqadj
          rcases forkQ_adj_forkV2 ha hb v.2 hqadj with hqB | hqL
          · exact hz_ne_xB (hidx_eq ▸ (hB_end_uniq v (z idx) w (hz_sp idx).1 hw_ev hzw).2
              ⟨hcz, hqB⟩)
          · obtain ⟨RL, hRL, hRLcol⟩ := hL_ray v
            have hc1 : col (RL.getVert 1) = (if b = 1 then forkMid k a b 2 v.1
                else forkLInt k a b v.1 1) := by
              have := (hRLcol 1 hb).2
              by_cases hb1 : b = 1
              · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
                exact this
            have hz_eq := (hray_edge_uniq hb RL hRL (fun d hd => (hRLcol d hd).1)
              (z idx) w (hz_sp idx).1 hw_ev hzw (hcz.trans (hL_sp v).2.1.symm)
              (hqL.trans hc1.symm)).1
            have := (hL_sp v).2.2.1; rw [← hz_eq] at this; omega
      · exact hw_odd
    exact hValid (forkInvalid_of_witness hT hw idx.1 idx.2 hcard2
      (z idx) (hz_sp idx).1 (hz_sp idx).2.1
      ⟨embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩,
        hembOdd_val _, (hz_sp idx).2.2⟩ hall_odd)
  -- **Exact even sources**: `{z idx | idx < 2N}` are ALL `2N` even vertices of degree `≥ 3`!
  have hz_inj : Function.Injective z := fun i₁ i₂ heq => by
    have hc := congrArg col heq
    rw [(hz_sp i₁).2.1, (hz_sp i₂).2.1] at hc
    exact Fin.ext (hsrcCol_inj hc)
  have heven_src_iff : ∀ u : S.verts, u.1.1 % 2 = 0 →
      (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx) := by
    have hsub : Finset.univ.image z ⊆
        (Finset.univ : Finset S.verts).filter (fun u => u.1.1 % 2 = 0 ∧ 3 ≤ S.coe.degree u) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨idx, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_sp idx).1, hz_deg3 idx⟩
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcard_src, Finset.card_image_of_injective _ hz_inj, Finset.card_fin])
    intro u hue
    constructor
    · intro hdeg
      have hmem : u ∈ Finset.univ.image z := heq_set ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue, hdeg⟩
      rcases Finset.mem_image.mp hmem with ⟨idx, _, rfl⟩
      exact ⟨idx, rfl⟩
    · rintro ⟨idx, rfl⟩; exact hz_deg3 idx
  have huS_eq : ∀ v : Fin N, uS v = z ⟨2 * v.1, by omega⟩ := fun v => by
    obtain ⟨idx, hidx⟩ := (heven_src_iff (uS v) (hS_sp v).1).mp (hS_sp v).2.2.1
    have hc : forkV1 v.1 = forkSourceColor idx.1 :=
      (hS_sp v).2.1.symm.trans ((congrArg col hidx).trans (hz_sp idx).2.1)
    have hcol2v : forkSourceColor (2 * v.1) = forkV1 v.1 := by
      simp only [forkSourceColor_def]; simp only [Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]
    have hi := hsrcCol_inj (hcol2v.trans hc)
    rw [hidx]; exact congrArg z (Fin.ext hi.symm)
  have huM_eq : ∀ v : Fin N, uM v = z ⟨2 * v.1, by omega⟩ := fun v => by
    obtain ⟨idx, hidx⟩ := (heven_src_iff (uM v) (hM_sp v).1).mp (hM_sp v).2.2.1
    have hc : forkV1 v.1 = forkSourceColor idx.1 :=
      (hM_sp v).2.1.symm.trans ((congrArg col hidx).trans (hz_sp idx).2.1)
    have hcol2v : forkSourceColor (2 * v.1) = forkV1 v.1 := by
      simp only [forkSourceColor_def]; simp only [Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]
    have hi := hsrcCol_inj (hcol2v.trans hc)
    rw [hidx]; exact congrArg z (Fin.ext hi.symm)
  have huL_eq : ∀ v : Fin N, uL v = z ⟨2 * v.1 + 1, by omega⟩ := fun v => by
    obtain ⟨idx, hidx⟩ := (heven_src_iff (uL v) (hL_sp v).1).mp (hL_sp v).2.2.1
    have hc : forkV2 v.1 = forkSourceColor idx.1 :=
      (hL_sp v).2.1.symm.trans ((congrArg col hidx).trans (hz_sp idx).2.1)
    have hcol2v1 : forkSourceColor (2 * v.1 + 1) = forkV2 v.1 := by
      simp only [forkSourceColor_def]
      simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * v.1 + 1) / 2 = v.1 by omega]
    have hi := hsrcCol_inj (hcol2v1.trans hc)
    rw [hidx]; exact congrArg z (Fin.ext hi.symm)
  -- **Universal non-core ray attachment**: every non-core neighbour of `sources[idx]` attaching
  -- to colour `forkSourceColor idx` in `S` MUST attach to `z idx`!
  have huniv_nonCore : ∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}) (hr₁ : r₁.1 ∉ C),
      T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
      ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
        (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx := by
    intro idx r₁ hr₁ hadjT u hue hcu ⟨w, hw_val, huw⟩
    have hw_eq : w = embOdd ⟨r₁, hr₁⟩ :=
      Subtype.ext (Subtype.ext (by rw [hembOdd_val]; exact hw_val))
    rw [hw_eq] at huw
    by_contra hne_z
    have hu_eq_xB : u = xB idx := (hclass_sub idx u hue hcu).resolve_left hne_z
    have hr1_ne_par : r₁ ≠ forkParent hT hw idx.1 idx.2 := by
      intro heq
      have huniq := (hcross_uniq idx (forkParent hT hw idx.1 idx.2)
        (forkParent_not_mem_C hT hw idx.2) (forkParent_spec hT hw idx.2).1.symm).choose_spec.2
      exact hne_z (huniq u ⟨hue, hcu, by
        have : embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩ =
            embOdd ⟨r₁, hr₁⟩ := congrArg embOdd (Subtype.ext heq.symm)
        rwa [this]⟩)
    have hrayN : IsRayNbr T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ r₁ := by
      by_contra hnot
      have huniq1 := (forkParent_exists_unique hT hw idx.2).choose_spec.2 r₁ ⟨hadjT.symm, hnot⟩
      have huniq2 := (forkParent_exists_unique hT hw idx.2).choose_spec.2
        (forkParent hT hw idx.1 idx.2) (forkParent_spec hT hw idx.2)
      exact hr1_ne_par (huniq1.trans huniq2.symm)
    have hu_lt3 : S.coe.degree u < 3 := by
      by_contra hge3
      obtain ⟨idx', hidx'⟩ := (heven_src_iff u hue).mp (by omega)
      have hc := (congrArg col hidx').symm.trans hcu
      rw [(hz_sp idx').2.1] at hc
      exact hne_z (hidx'.trans (congrArg z (Fin.ext (hsrcCol_inj hc))))
    let v : Fin N := ⟨idx.1 / 2, by omega⟩
    have hu_ev_nbr : ∃ wB : S.verts, wB.1.1 % 2 = 0 ∧ S.coe.Adj u wB := by
      rw [hu_eq_xB]; dsimp only [xB]
      split_ifs with hev
      · have hsp := (hB_chain v).choose_spec.choose_spec.1 ⟨a - 1, by omega⟩
        exact ⟨uB v ⟨a - 1, by omega⟩, hsp.1, hsp.2.2.2.2.symm⟩
      · have hsp := (hB_chain v).choose_spec.choose_spec.1 ⟨0, by omega⟩
        exact ⟨vB v ⟨0, by omega⟩, hsp.2.1, hsp.2.2.2.2⟩
    rcases hu_ev_nbr with ⟨wB, hwB_ev, huwB⟩
    have hu_deg2 : S.coe.degree u = 2 := by
      have hne_nbr : embOdd ⟨r₁, hr₁⟩ ≠ wB := fun h => by
        have hv := congrArg (fun x : S.verts => x.1.1) h; rw [hembOdd_val] at hv; omega
      have hsub : ({embOdd ⟨r₁, hr₁⟩, wB} : Finset S.verts) ⊆ S.coe.neighborFinset u := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [SimpleGraph.mem_neighborFinset]; rcases hq with rfl | rfl <;> assumption
      have hge2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne_nbr, SimpleGraph.card_neighborFinset_eq_degree] at hge2
      omega
    obtain ⟨m, ℓ, hℓ, R, hm1, hRp, hRlen, _, hRodd, hRdeg2, hRleaf⟩ :=
      fork_valid_lift_nonCore_ray hT hw hcross_src embOdd hembOdd_val hembOdd_inj hdeg_odd
        hodd_adj idx r₁ hr₁ hrayN u hue huw
    have hRodd' : ∀ d, 1 ≤ d → d ≤ R.length → (R.getVert d).1.1 % 2 = 1 := fun d hd1 hdL => by
      obtain ⟨w', hw', hRd, _⟩ := hRodd d hd1 (by omega)
      rw [hRd, hembOdd_val]; omega
    have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
        (P : S.coe.Walk a₁ b₁), P.IsPath → (P.copy ha1 hb1).IsPath := by
      rintro _ _ _ _ rfl rfl P hP; exact hP
    by_cases hsplit : ∃ (j : ℕ) (_ : 0 < j) (hjL : j < a),
        vB v ⟨j - 1, by omega⟩ ≠ uB v ⟨j, hjL⟩
    · rcases hsplit with ⟨j, hj0, hjL, hsp_ne⟩
      have huniq_sp := (hB_chain v).choose_spec.choose_spec.2.2.1
      have hsp_deg := ((hB_chain v).choose_spec.choose_spec.2.1 j hj0 hjL).2 hsp_ne
      by_cases hev : idx.1 % 2 = 0
      · obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ :=
          (hB_chain v).choose_spec.choose_spec.2.2.2 j a hjL le_rfl (fun j' h1 h2 => by
            by_contra hne; have := huniq_sp j j' hj0 hjL (by omega) h2 hsp_ne hne; omega)
        have hu_eq_vB : vB v ⟨a - 1, by omega⟩ = u := by
          refine Eq.trans ?_ hu_eq_xB.symm; dsimp only [xB]; simp only [hev, ↓reduceIte]; rfl
        let W' : S.coe.Walk (uB v ⟨j, hjL⟩) u := W.copy rfl hu_eq_vB
        obtain ⟨Qp, hQp, hQlen, _, hQdeg2⟩ := fork_valid_glue_even_odd W' R
          (hcp rfl hu_eq_vB W hWp)
          (fun d hd => by
            dsimp only [W'] at hd ⊢
            rw [SimpleGraph.Walk.length_copy] at hd
            rw [SimpleGraph.Walk.getVert_copy]
            exact (hWcol d (by omega)).1)
          (fun d h0 hL => by
            dsimp only [W'] at hL ⊢
            rw [SimpleGraph.Walk.length_copy] at hL
            rw [SimpleGraph.Walk.getVert_copy]
            exact hWdeg2 d h0 (by omega))
          hu_deg2 hRp (by omega) hRodd' (fun d h0 hL => hRdeg2 d h0 (by omega))
        exact tree_path_not_both_leaves hS_tree.1 hS_src Qp hQp
          (by dsimp only [W'] at hQlen; rw [SimpleGraph.Walk.length_copy] at hQlen; omega)
          hQdeg2 hsp_deg.2 hRleaf
      · obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ :=
          (hB_chain v).choose_spec.choose_spec.2.2.2 0 j hj0 (by omega) (fun j' h1 h2 => by
            by_contra hne; have := huniq_sp j j' hj0 hjL h1 (by omega) hsp_ne hne; omega)
        have hu_eq_uB : uB v ⟨0, by omega⟩ = u := by
          refine Eq.trans ?_ hu_eq_xB.symm; dsimp only [xB]; simp only [hev, ↓reduceIte]; rfl
        let W' : S.coe.Walk (vB v ⟨j - 1, by omega⟩) u := W.reverse.copy rfl hu_eq_uB
        obtain ⟨Qp, hQp, hQlen, _, hQdeg2⟩ := fork_valid_glue_even_odd W' R
          (hcp rfl hu_eq_uB W.reverse hWp.reverse)
          (fun d hd => by
            dsimp only [W'] at hd ⊢
            rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hd
            rw [SimpleGraph.Walk.getVert_copy,
              congrArg (fun z : S.verts => z.1.1 % 2) (SimpleGraph.Walk.getVert_reverse W d)]
            exact (hWcol (W.length - d) (by omega)).1)
          (fun d h0 hL => by
            dsimp only [W'] at hL ⊢
            rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hL
            rw [SimpleGraph.Walk.getVert_copy,
              congrArg (fun z : S.verts => S.coe.degree z) (SimpleGraph.Walk.getVert_reverse W d)]
            exact hWdeg2 (W.length - d) (by omega) (by omega))
          hu_deg2 hRp (by omega) hRodd' (fun d h0 hL => hRdeg2 d h0 (by omega))
        exact tree_path_not_both_leaves hS_tree.1 hS_src Qp hQp
          (by dsimp only [W'] at hQlen
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hQlen; omega)
          hQdeg2 hsp_deg.1 hRleaf
    · push Not at hsplit
      obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ :=
        (hB_chain v).choose_spec.choose_spec.2.2.2 0 a ha le_rfl (fun j h0 hjL => hsplit j h0 hjL)
      have hglued : ∃ (w₀ : S.verts) (Qp : S.coe.Walk w₀ (embOdd ⟨ℓ, hℓ⟩)),
          Qp.IsPath ∧ Qp.length = a + m ∧ u ∈ Qp.support ∧
          (∀ d, 0 < d → d < Qp.length → S.coe.degree (Qp.getVert d) = 2) := by
        by_cases hev : idx.1 % 2 = 0
        · have hu_eq_vB : vB v ⟨a - 1, by omega⟩ = u := by
            refine Eq.trans ?_ hu_eq_xB.symm; dsimp only [xB]; simp only [hev, ↓reduceIte]; rfl
          let W' : S.coe.Walk (uB v ⟨0, by omega⟩) u := W.copy rfl hu_eq_vB
          obtain ⟨Qp, hQp, hQlen, huQ, hQdeg2⟩ := fork_valid_glue_even_odd W' R
            (hcp rfl hu_eq_vB W hWp)
            (fun d hd => by
              dsimp only [W'] at hd ⊢
              rw [SimpleGraph.Walk.length_copy] at hd
              rw [SimpleGraph.Walk.getVert_copy]
              exact (hWcol d (by omega)).1)
            (fun d h0 hL => by
              dsimp only [W'] at hL ⊢
              rw [SimpleGraph.Walk.length_copy] at hL
              rw [SimpleGraph.Walk.getVert_copy]
              exact hWdeg2 d h0 (by omega))
            hu_deg2 hRp (by omega) hRodd' (fun d h0 hL => hRdeg2 d h0 (by omega))
          exact ⟨uB v ⟨0, by omega⟩, Qp, hQp, by
            dsimp only [W'] at hQlen; rw [SimpleGraph.Walk.length_copy] at hQlen; omega,
            huQ, hQdeg2⟩
        · have hu_eq_uB : uB v ⟨0, by omega⟩ = u := by
            refine Eq.trans ?_ hu_eq_xB.symm; dsimp only [xB]; simp only [hev, ↓reduceIte]; rfl
          let W' : S.coe.Walk (vB v ⟨a - 1, by omega⟩) u := W.reverse.copy rfl hu_eq_uB
          obtain ⟨Qp, hQp, hQlen, huQ, hQdeg2⟩ := fork_valid_glue_even_odd W' R
            (hcp rfl hu_eq_uB W.reverse hWp.reverse)
            (fun d hd => by
              dsimp only [W'] at hd ⊢
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hd
              rw [SimpleGraph.Walk.getVert_copy,
                congrArg (fun z : S.verts => z.1.1 % 2) (SimpleGraph.Walk.getVert_reverse W d)]
              exact (hWcol (W.length - d) (by omega)).1)
            (fun d h0 hL => by
              dsimp only [W'] at hL ⊢
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hL
              rw [SimpleGraph.Walk.getVert_copy,
                congrArg (fun z : S.verts => S.coe.degree z)
                  (SimpleGraph.Walk.getVert_reverse W d)]
              exact hWdeg2 (W.length - d) (by omega) (by omega))
            hu_deg2 hRp (by omega) hRodd' (fun d h0 hL => hRdeg2 d h0 (by omega))
          exact ⟨vB v ⟨a - 1, by omega⟩, Qp, hQp, by
            dsimp only [W'] at hQlen
            rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse] at hQlen; omega,
            huQ, hQdeg2⟩
      rcases hglued with ⟨w₀, Qp, hQp, hQlen, huQ, hQdeg2⟩
      obtain ⟨u', v', Qext, hQext2, hQext_len, hQext_sub, _, hv'_eq, _, hQext_cases⟩ :=
        tree_extend_twoPath hS_tree hS_src Qp hQp (by omega) hQdeg2
      have hv' : v' = embOdd ⟨ℓ, hℓ⟩ := hv'_eq (by omega)
      subst hv'
      have hQext_ray : IsRay S.coe Qext.length Qext := by
        rcases hQext_cases with hR1 | hR2 | ⟨_, h3⟩
        · exact hR1
        · exfalso; have : 3 ≤ S.coe.degree (embOdd ⟨ℓ, hℓ⟩) := hR2.2.1; omega
        · exfalso; omega
      have hgt_len : a < Qext.length := by omega
      have hodd_hit : ∃ i ≤ Qext.length, (Qext.getVert i).1.1 % 2 = 1 :=
        ⟨Qext.length, le_rfl, by rw [Qext.getVert_length, hembOdd_val]; omega⟩
      have hQext_ext := ((hgt_a Qext.length hgt_len).2 u' (embOdd ⟨ℓ, hℓ⟩) Qext hQext_ray
        (Or.inl hodd_hit)).1
      obtain ⟨d, hd_eq, hd_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hQext_sub huQ)
      have hd_pos : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        rw [hd0, Qext.getVert_zero] at hd_eq
        have : 3 ≤ S.coe.degree u' := hQext_ray.2.1; rw [hd_eq] at this; omega
      have hd_lt : d < Qext.length := by
        by_contra hge; have hdL : d = Qext.length := by omega
        rw [hdL, Qext.getVert_length] at hd_eq
        have hv := congrArg (fun q : S.verts => q.1.1) hd_eq; rw [hembOdd_val] at hv; omega
      have hodd_u := hQext_ext.1 d hd_pos hd_lt
      rw [hd_eq] at hodd_u; omega
  have hshort_odd_leaf : ∀ t, 1 ≤ t → t < a → ∀ ℓ ∈ rayLeaves S.coe t, ℓ.1.1 % 2 = 1 :=
    fun t ht1 hta => fork_valid_short_odd_leaf hT hw hcross_src eIso embOdd hembOdd_val
      hembOdd_inj hdeg_odd hodd_adj z (fun idx => (hz_sp idx).1) hz_deg3 hcross_uniq huniv_nonCore
      t ht1 hta
  -- Now prove every `E_v^a` is UNBROKEN!
  have hB_unbroken : ∀ v : Fin N,
      ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
        W.IsPath ∧ W.length = a ∧
        (∀ d (hd : d ≤ a), (W.getVert d).1.1 % 2 = 0 ∧
          col (W.getVert d) = (if d = 0 then forkV2 v.1
            else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
        (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2) := by
    intro v
    have hno_sp : ∀ j, (hj0 : 0 < j) → (hjL : j < a) →
        vB v ⟨j - 1, by omega⟩ = uB v ⟨j, hjL⟩ := by
      intro j hj0 hjL
      by_contra hne
      have hsp_deg := ((hB_chain v).choose_spec.choose_spec.2.1 j hj0 hjL).2 hne
      have huniq_sp := (hB_chain v).choose_spec.choose_spec.2.2.1
      obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ :=
        (hB_chain v).choose_spec.choose_spec.2.2.2 0 j hj0 (by omega) (fun j' h1 h2 => by
          by_contra hne'; have := huniq_sp j j' hj0 hjL h1 (by omega) hne hne'; omega)
      have huB_deg3 : 3 ≤ S.coe.degree (uB v ⟨0, by omega⟩) := by
        by_cases hEq : uB v ⟨0, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩
        · rw [hEq]; exact hz_deg3 ⟨2 * v.1 + 1, by omega⟩
        · exfalso
          have hsp0 := (hB_chain v).choose_spec.choose_spec.1 ⟨0, by omega⟩
          have hcol0 : col (uB v ⟨0, by omega⟩) = forkV2 v.1 := by
            have := hsp0.2.2.1; simp only [Fin.val_castSucc, ↓reduceIte] at this; exact this
          have hcol2v1 : forkSourceColor (2 * v.1 + 1) = forkV2 v.1 := by
            simp only [forkSourceColor_def]
            simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte,
              show (2 * v.1 + 1) / 2 = v.1 by omega]
          have hnbr_uniq : ∀ w : S.verts, S.coe.Adj (uB v ⟨0, by omega⟩) w →
              w = vB v ⟨0, by omega⟩ := by
            intro w hadj
            rcases fork_even_adj_char hw hspec hcross_src hx hpat hsp0.1 hadj with
              ⟨hw_ev, _, hq2m, hqadj⟩ | ⟨hw_odd, idx', hidx', hcu', hwT, hwNC, hadjT⟩
            · change Q.toSimpleGraph.Adj (col (uB v ⟨0, by omega⟩)) (col w) at hqadj
              rw [hcol0] at hqadj
              rcases forkQ_adj_forkV2 ha hb v.2 hqadj with hqB | hqL
              · have hcol_vB0 : col (vB v ⟨0, by omega⟩) =
                    (if a = 1 then forkV1 v.1 else forkBInt k a b v.1 1) := by
                  have hc := hsp0.2.2.2.1
                  by_cases ha1 : a = 1
                  · simp only [ha1, Fin.val_succ, show ¬(0 + 1 = 0) by omega, lt_irrefl,
                      ↓reduceIte] at hc ⊢; exact hc
                  · simp only [ha1, Fin.val_succ, show ¬(0 + 1 = 0) by omega,
                      show 0 + 1 < a by omega, ↓reduceIte] at hc ⊢; exact hc
                have hq1m : forkV2 v.1 ∈ Q.vertices :=
                  (forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inr rfl⟩)
                obtain ⟨_, _, huniq⟩ :=
                  fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1m hq2m hqadj
                have h1 := huniq (uB v ⟨0, by omega⟩, w) ⟨hsp0.1, hw_ev, hcol0, rfl, hadj⟩
                have h2 := huniq (uB v ⟨0, by omega⟩, vB v ⟨0, by omega⟩)
                  ⟨hsp0.1, hsp0.2.1, hcol0, hcol_vB0.trans hqB.symm, hsp0.2.2.2.2⟩
                exact congrArg Prod.snd (h1.trans h2.symm)
              · exfalso
                obtain ⟨RL, hRL, hRLcol⟩ := hL_ray v
                have hc1 : col (RL.getVert 1) = (if b = 1 then forkMid k a b 2 v.1
                    else forkLInt k a b v.1 1) := by
                  have := (hRLcol 1 hb).2
                  by_cases hb1 : b = 1
                  · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢
                    exact this
                  · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega,
                      ↓reduceIte] at this ⊢; exact this
                have hu_eq := (hray_edge_uniq hb RL hRL (fun d hd => (hRLcol d hd).1)
                  (uB v ⟨0, by omega⟩) w hsp0.1 hw_ev hadj (hcol0.trans (hL_sp v).2.1.symm)
                  (hqL.trans hc1.symm)).1
                exact hEq (hu_eq.trans (huL_eq v))
            · exfalso
              have hidx_eq : idx' = 2 * v.1 + 1 :=
                hsrcCol_inj (hcu'.symm.trans (hcol0.trans hcol2v1.symm))
              subst hidx_eq
              exact hEq (huniv_nonCore ⟨2 * v.1 + 1, by omega⟩ ⟨w.1.1 / 2, hwT⟩ hwNC hadjT
                (uB v ⟨0, by omega⟩) hsp0.1 (hcol0.trans hcol2v1.symm)
                ⟨w, by dsimp only; omega, hadj⟩)
          have hdeg1 : S.coe.degree (uB v ⟨0, by omega⟩) = 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have heq : S.coe.neighborFinset (uB v ⟨0, by omega⟩) = {vB v ⟨0, by omega⟩} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              exact ⟨hnbr_uniq w, fun h => h ▸ hsp0.2.2.2.2⟩
            rw [heq, Finset.card_singleton]
          exact tree_path_not_both_leaves hS_tree.1 hS_src W hWp (by omega)
            (fun d h0 hL => hWdeg2 d h0 (by omega)) hdeg1 hsp_deg.1
      dsimp only [uB, vB] at huB_deg3 hsp_deg
      have hW_ray : IsRay S.coe j W :=
        ⟨⟨hWp, by omega, hj0, by omega, by omega,
          fun d h0 hL => hWdeg2 d h0 (by omega)⟩, huB_deg3, hsp_deg.1⟩
      have hleaf_mem : vB v ⟨j - 1, by omega⟩ ∈ rayLeaves S.coe j :=
        mem_rayLeaves_iff_local.mpr ⟨uB v ⟨0, by omega⟩, W, hW_ray⟩
      have hodd_leaf := hshort_odd_leaf j hj0 hjL _ hleaf_mem
      dsimp only [vB] at hodd_leaf
      have hev_leaf := ((hB_chain v).choose_spec.choose_spec.1 ⟨j - 1, by omega⟩).2.1
      omega
    obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ :=
      (hB_chain v).choose_spec.choose_spec.2.2.2 0 a ha le_rfl hno_sp
    have h1 : uB v ⟨0, by omega⟩ = xB ⟨2 * v.1 + 1, by omega⟩ := by
      dsimp only [xB]; simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have h2 : vB v ⟨a - 1, by omega⟩ = xB ⟨2 * v.1, by omega⟩ := by
      dsimp only [xB]; simp only [Nat.mul_mod_right, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    refine ⟨W.copy h1 h2, ?_, by rw [SimpleGraph.Walk.length_copy]; omega, fun d hd => ?_,
      fun d h0 hL => ?_⟩
    · have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
          (P : S.coe.Walk a₁ b₁), P.IsPath → (P.copy ha1 hb1).IsPath := by
        rintro _ _ _ _ rfl rfl P hP; exact hP
      exact hcp h1 h2 _ hWp
    · rw [SimpleGraph.Walk.getVert_copy]
      have hc := hWcol d (by omega)
      refine ⟨hc.1, ?_⟩
      simpa only [Nat.zero_add] using hc.2
    · rw [SimpleGraph.Walk.getVert_copy]; exact hWdeg2 d h0 (by omega)
  -- Assemble all 6 conclusions of `fork_valid_claims`!
  refine ⟨z, xB, leafS, leafM, leafL,
    fun idx => ⟨(hz_sp idx).1, (hz_sp idx).2.1, hz_deg3 idx,
      embOdd ⟨forkParent hT hw idx.1 idx.2, forkParent_not_mem_C hT hw idx.2⟩, hembOdd_val _,
      (hz_sp idx).2.2⟩,
    heven_src_iff,
    fun idx => ⟨(hxB_sp idx).1, (hxB_sp idx).2, fun u hue hcu => hclass_sub idx u hue hcu⟩,
    hS_inj, hM_inj, hL_inj, fun v => ⟨?_, ?_, ?_⟩, huniv_nonCore, hB_unbroken⟩
  · obtain ⟨R, hR, hRcol⟩ := hS_ray v
    have h1 := huS_eq v
    have hcp : ∀ {a₁ a₂ b₁ : S.verts} (he : a₁ = a₂) (P : S.coe.Walk a₁ b₁),
        IsRay S.coe a P → IsRay S.coe a (P.copy he rfl) := by
      rintro _ _ _ rfl P hP; exact hP
    exact ⟨R.copy h1 rfl, hcp h1 R hR, fun d hd => by
      rw [SimpleGraph.Walk.getVert_copy]; exact hRcol d hd⟩
  · obtain ⟨R, hR, hRcol⟩ := hM_ray v
    have h1 := huM_eq v
    have hcp : ∀ {a₁ a₂ b₁ : S.verts} (he : a₁ = a₂) (P : S.coe.Walk a₁ b₁),
        IsRay S.coe b P → IsRay S.coe b (P.copy he rfl) := by
      rintro _ _ _ rfl P hP; exact hP
    exact ⟨R.copy h1 rfl, hcp h1 R hR, fun d hd => by
      rw [SimpleGraph.Walk.getVert_copy]; exact hRcol d hd⟩
  · obtain ⟨R, hR, hRcol⟩ := hL_ray v
    have h1 := huL_eq v
    have hcp : ∀ {a₁ a₂ b₁ : S.verts} (he : a₁ = a₂) (P : S.coe.Walk a₁ b₁),
        IsRay S.coe b P → IsRay S.coe b (P.copy he rfl) := by
      rintro _ _ _ rfl P hP; exact hP
    exact ⟨R.copy h1 rfl, hcp h1 R hR, fun d hd => by
      rw [SimpleGraph.Walk.getVert_copy]; exact hRcol d hd⟩

/-- **Claims 3–6 + Unbroken `E_v^a`**: For any valid (`¬ForkInvalid`) rainbow `T`-copy `S`:
1. Every even vertex `z idx` adjacent to `embOdd (forkParent idx)` has `3 ≤ S.coe.degree (z idx)`.
2. `{z idx | idx < 2N}` are ALL `2N` even vertices of `S` of degree `≥ 3`.
3. For every `idx < 2N`, every even vertex of `S` with colour `forkSourceColor idx` is either
   `z idx` or the `E_{idx/2}^a`-endpoint `xB idx`.
4. Even rays `RS`, `RM`, `RL` are rooted at `z (2v)` / `z (2v + 1)` with injective leaves.
5. Every non-core neighbour of `sources[idx]` attaching to colour `forkSourceColor idx` in `S`
   attaches to `z idx`.
6. Every `E_v^a` is a SINGLE unbroken length-`a` even-vertex path from `xB (2v + 1)` to `xB (2v)`
   with all internal vertices of degree `2`. -/
theorem fork_valid_claims {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hValid : ¬ForkInvalid hT hw S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    let N := 2 * k * (2 * k)
    let C := coreVerts (forkCoreMap k a b sources raysA raysB)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (z xB : Fin (2 * N) → S.verts) (leafS leafM leafL : Fin N → S.verts),
      (∀ idx : Fin (2 * N), (z idx).1.1 % 2 = 0 ∧ col (z idx) = forkSourceColor idx.1 ∧
        3 ≤ S.coe.degree (z idx) ∧
        ∃ hp : S.verts, hp.1.1 = 2 * (forkParent hT hw idx.1 idx.2).1 + 1 ∧
          S.coe.Adj (z idx) hp) ∧
      (∀ u : S.verts, u.1.1 % 2 = 0 → (3 ≤ S.coe.degree u ↔ ∃ idx : Fin (2 * N), u = z idx)) ∧
      (∀ idx : Fin (2 * N), (xB idx).1.1 % 2 = 0 ∧ col (xB idx) = forkSourceColor idx.1 ∧
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          u = z idx ∨ u = xB idx) ∧
      Function.Injective leafS ∧ Function.Injective leafM ∧ Function.Injective leafL ∧
      (∀ v : Fin N,
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafS v), IsRay S.coe a R ∧
          ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1, by omega⟩) (leafM v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV1 v.1
              else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
        (∃ R : S.coe.Walk (z ⟨2 * v.1 + 1, by omega⟩) (leafL v), IsRay S.coe b R ∧
          ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
            col (R.getVert d) = (if d = 0 then forkV2 v.1
              else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1))) ∧
      (∀ (idx : Fin (2 * N)) (r₁ : {w // w ∈ T.vertices}), r₁.1 ∉ C →
        T.toSimpleGraph.Adj r₁.1 (sources.getD idx.1 0) →
        ∀ u : S.verts, u.1.1 % 2 = 0 → col u = forkSourceColor idx.1 →
          (∃ w : S.verts, w.1.1 = 2 * r₁.1 + 1 ∧ S.coe.Adj u w) → u = z idx) ∧
      (∀ v : Fin N,
        ∃ W : S.coe.Walk (xB ⟨2 * v.1 + 1, by omega⟩) (xB ⟨2 * v.1, by omega⟩),
          W.IsPath ∧ W.length = a ∧
          (∀ d ≤ a, (W.getVert d).1.1 % 2 = 0 ∧
            col (W.getVert d) = (if d = 0 then forkV2 v.1
              else if d < a then forkBInt k a b v.1 d else forkV1 v.1)) ∧
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) :=
  @fork_valid_claims_aux T hT k a b sources raysA raysB hw hspec hcross_src x hx hpat S
    _ _ _ _ _ _ hIso hRain hValid
    (fork_R_b_rays hT hw hspec hcross_src hx hpat hIso hRain)
    (fork_R_a_rays hT hw hspec hcross_src hx hpat hIso hRain)
    (fork_gt_a_external hT hw hspec hcross_src hx hpat hIso hRain)
    (fork_even_source_card hT hw hspec hcross_src hIso hRain)

end ForkValidClaims

end Papers.arxiv_2301_01696
