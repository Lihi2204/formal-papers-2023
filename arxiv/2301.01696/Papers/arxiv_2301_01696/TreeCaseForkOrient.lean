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


public import Papers.arxiv_2301_01696.TreeCaseForkOrientAux
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 (Forks): Claim 7 (Orientation 0 via `degl` Threshold Counting)

Proves `fork_valid_orientation_zero`: in any valid (`¬ForkInvalid`) rainbow `T`-copy `S`,
every bridge `E_v^a` (`v < N`) satisfies Orientation 0
(`xB (2v + 1) = z (2v + 1) ∧ xB (2v) ≠ z (2v)`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkOrient

private theorem mem_rayNbrs_iff_local {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {s w : V} : w ∈ rayNbrs G s ↔ G.Adj s w ∧ IsRayNbr G s w := by
  classical simp [rayNbrs_def]

/-- Core of `fork_valid_orientation_zero`, parameterized abstractly over `S.coe.LocallyFinite`. -/
private theorem fork_valid_orientation_zero_aux {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {instLF instLF1 : S.coe.LocallyFinite}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hDichot : have : S.coe.LocallyFinite := instLF1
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
            (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) ∧
        (∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1) ∧
        (∀ v : Fin N,
          (xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
            xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) ∨
          (xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩ ∧
            xB ⟨2 * v.1 + 1, by omega⟩ ≠ z ⟨2 * v.1 + 1, by omega⟩))) :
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
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) ∧
      (∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1) ∧
      (∀ v : Fin N,
        xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
        xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) := by
  let _ : S.coe.LocallyFinite := instLF
  cases Subsingleton.elim instLF1 instLF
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
    intro i₁ i₂ h; simp only [forkSourceColor_def] at h
    split_ifs at h with h1 h2 h2
    all_goals try simp only [forkV1_def] at h
    all_goals try simp only [forkV2_def] at h
    all_goals omega
  obtain ⟨eIso⟩ := hIso
  have hS_fin : Finite S.verts := Finite.of_equiv _ eIso.symm.toEquiv
  let _ : Fintype S.verts := Fintype.ofFinite S.verts
  have hS_tree : S.coe.IsTree := iso_isTree eIso hT
  have hS_src : ∃ w : S.verts, 3 ≤ S.coe.degree w := by
    have hs0 := forkSource_mem_T hw (by omega : 0 < 2 * N)
    have hm0 : sources.getD 0 0 ∈ sources := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _
    refine ⟨eIso.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
    have hd := eIso.degree_eq (eIso.symm ⟨sources.getD 0 0, hs0⟩)
    rw [eIso.apply_symm_apply] at hd; rw [← hd]; exact (hw.hsrc_fork _ hm0).2.2.1
  -- Unpack `fork_valid_orient_dichot`.
  obtain ⟨z, xB, leafS, leafM, leafL, hz_sp, heven_src, hxB_sub,
      hS_inj, hM_inj, hL_inj, hR_all, huniv_nonCore, hB_unbroken, hxB_deg1, horient_dichot⟩ :=
    hDichot
  have hz_inj : Function.Injective z := fun i₁ i₂ h => by
    have hc : col (z i₁) = col (z i₂) := congrArg col h
    have h1 := (hz_sp i₁).2.1; have h2 := (hz_sp i₂).2.1
    dsimp only [col] at hc; dsimp only at h1 h2; rw [h1, h2] at hc
    exact Fin.ext (hsrcCol_inj hc)
  obtain ⟨hodd_all, hodd_adj_val⟩ := fork_odd_emb_spec hT hw hspec ⟨eIso⟩ hRain
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  have hembOdd_inj : Function.Injective embOdd := fun w₁ w₂ h => by
    have := congrArg (fun u : S.verts => u.1.1) h; dsimp only [embOdd] at this
    exact Subtype.ext (Subtype.ext (by omega))
  obtain ⟨embOdd', hembOdd'_val, _, hdeg_odd', _⟩ :=
    fork_valid_odd_emb hT hw hspec hcross_src ⟨eIso⟩ hRain
  have hdeg_odd : ∀ w (hwn : w.1 ∉ C), S.coe.degree (embOdd ⟨w, hwn⟩) = T.induced.degree w :=
    fun w hwn => by
      have heq : embOdd ⟨w, hwn⟩ = embOdd' ⟨w, hwn⟩ :=
        Subtype.ext (Subtype.ext (by dsimp only [embOdd]; exact (hembOdd'_val ⟨w, hwn⟩).symm))
      rw [heq]; exact hdeg_odd' w hwn
  have hodd_adj : ∀ (w₁ w₂ : {v // v ∈ T.vertices}) (h1 : w₁.1 ∉ C) (h2 : w₂.1 ∉ C),
      T.induced.Adj w₁ w₂ ↔ S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩) :=
    fun w₁ w₂ h1 h2 => hodd_adj_val w₁ w₂ h1 h2 _ _ rfl rfl
  have hodd_is_emb : ∀ u : S.verts, u.1.1 % 2 = 1 →
      ∃ (w : {v // v ∈ T.vertices}) (hwn : w.1 ∉ C), u = embOdd ⟨w, hwn⟩ := fun u huo => by
    rcases (quotientHost_mem_vertices_iff u.1.1).mp u.1.2 with ⟨g, _, hg⟩ | ⟨w, hwV, hwn, hwu⟩
    · omega
    · exact ⟨⟨w, hwV⟩, hwn, Subtype.ext (Subtype.ext (by dsimp only [embOdd]; exact hwu))⟩
  -- Helper: any even vertex adjacent to an odd vertex `embOdd w` is some `z idx` (hence `deg ≥ 3`)!
  have hev_adj_odd_is_z : ∀ (u w : S.verts), u.1.1 % 2 = 0 → w.1.1 % 2 = 1 →
      S.coe.Adj u w → ∃ idx : Fin (2 * N), u = z idx ∧
        T.toSimpleGraph.Adj (w.1.1 / 2) (sources.getD idx.1 0) := by
    intro u w hue hwo huw
    rcases fork_even_adj_char hw hspec hcross_src hx hpat hue huw with
      ⟨hwe, _⟩ | ⟨_, idx, hidx, hcu, hwT, hwNC, hadjT⟩
    · omega
    · exact ⟨⟨idx, hidx⟩,
        huniv_nonCore ⟨idx, hidx⟩ ⟨w.1.1 / 2, hwT⟩ hwNC hadjT u hue hcu
          ⟨w, by dsimp only; omega, huw⟩, hadjT⟩
  -- Helper: every `z idx` is adjacent to `embOdd (forkParent idx)`.
  have hS_odd_ray_to_T : ∀ (u : S.verts) (sT : {v // v ∈ T.vertices})
      (hdeg_sT : 3 ≤ T.induced.degree sT) (w₁ : {v // v ∈ T.vertices}) (hw₁ : w₁.1 ∉ C),
      T.induced.Adj sT w₁ →
      (∀ (w : {v // v ∈ T.vertices}) (hwn : w.1 ∉ C), w = sT → u = embOdd ⟨w, hwn⟩) →
      IsRayNbr S.coe u (embOdd ⟨w₁, hw₁⟩) → IsRayNbr T.induced sT w₁ := by
    intro u sT hdeg_sT w₁ hw₁ hadj_sw hu_if hrayS
    rcases hrayS with ⟨m, _, ℓS, R, hR, hR1⟩
    have hm1 : 1 ≤ m := hR.1.2.2.1
    have hRlen : R.length = m := hR.1.2.1
    -- By induction on `d ∈ [1, m]`, every `R.getVert d` is ODD!
    have hR_odd : ∀ d, 1 ≤ d → d ≤ m → (R.getVert d).1.1 % 2 = 1 := by
      intro d hd1 hdm
      induction d with
      | zero => omega
      | succ d' ih =>
        by_cases hd0 : d' = 0
        · subst hd0; rw [hR1]; dsimp only [embOdd]; omega
        · have hprev_odd := ih (by omega) (by omega)
          have hadj := R.adj_getVert_succ (i := d') (by omega)
          by_contra hev
          have hev' : (R.getVert (d' + 1)).1.1 % 2 = 0 := by omega
          obtain ⟨idx, hEq, _⟩ := hev_adj_odd_is_z _ _ hev' hprev_odd hadj.symm
          have hdeg3 : 3 ≤ S.coe.degree (R.getVert (d' + 1)) := hEq ▸ (hz_sp idx).2.2.1
          by_cases hlast : d' + 1 = m
          · have hdeg1 : S.coe.degree (R.getVert (d' + 1)) = 1 := by
              rw [hlast, ← hRlen, R.getVert_length]; exact hR.2.2
            omega
          · have hdeg2 := hR.1.2.2.2.2.2 (d' + 1) (by omega) (by omega); omega
    let gT : Fin (m + 1) → {v // v ∈ T.vertices} := fun d =>
      if hd0 : d.1 = 0 then sT
      else (hodd_is_emb (R.getVert d.1) (hR_odd d.1 (by omega) (by omega))).choose
    have hgT_emb : ∀ (d : Fin (m + 1)) (hd0 : d.1 ≠ 0),
        ∃ hwn : (gT d).1 ∉ C, R.getVert d.1 = embOdd ⟨gT d, hwn⟩ := fun d hd0 => by
      dsimp only [gT]; simp only [hd0, ↓reduceDIte]
      exact (hodd_is_emb (R.getVert d.1) (hR_odd d.1 (by omega) (by omega))).choose_spec
    have hgT_inj : Function.Injective gT := fun d₁ d₂ h => by
      by_cases h1 : d₁.1 = 0
      · by_cases h2 : d₂.1 = 0
        · exact Fin.ext (by omega)
        · exfalso
          obtain ⟨hwn, hR_eq⟩ := hgT_emb d₂ h2
          dsimp only [gT] at h; simp only [h1, ↓reduceDIte] at h
          have hu_eq : R.getVert 0 = R.getVert d₂.1 :=
            R.getVert_zero.trans ((hu_if (gT d₂) hwn h.symm).trans hR_eq.symm)
          rw [SimpleGraph.Walk.getVert_eq_support_getElem R (Nat.zero_le _),
            SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at hu_eq
          have := hR.1.1.support_nodup.getElem_inj_iff.mp hu_eq; omega
      · by_cases h2 : d₂.1 = 0
        · exfalso
          obtain ⟨hwn, hR_eq⟩ := hgT_emb d₁ h1
          dsimp only [gT] at h; simp only [h2, ↓reduceDIte] at h
          have hu_eq : R.getVert 0 = R.getVert d₁.1 :=
            R.getVert_zero.trans ((hu_if (gT d₁) hwn h).trans hR_eq.symm)
          rw [SimpleGraph.Walk.getVert_eq_support_getElem R (Nat.zero_le _),
            SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at hu_eq
          have := hR.1.1.support_nodup.getElem_inj_iff.mp hu_eq; omega
        · obtain ⟨hw1, hR1'⟩ := hgT_emb d₁ h1
          obtain ⟨hw2, hR2'⟩ := hgT_emb d₂ h2
          have hRe : R.getVert d₁.1 = R.getVert d₂.1 :=
            hR1'.trans ((congrArg embOdd (Subtype.ext h)).trans hR2'.symm)
          rw [SimpleGraph.Walk.getVert_eq_support_getElem R (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at hRe
          exact Fin.ext (hR.1.1.support_nodup.getElem_inj_iff.mp hRe)
    have hgT_adj : ∀ d : Fin m, T.induced.Adj (gT d.castSucc) (gT d.succ) := fun d => by
      by_cases hd0 : d.1 = 0
      · have h0 : gT d.castSucc = sT := by dsimp only [gT]; simp [hd0]
        obtain ⟨hw', hR'⟩ := hgT_emb d.succ (by simp)
        have h1 : gT d.succ = w₁ := by
          have : embOdd ⟨gT d.succ, hw'⟩ = embOdd ⟨w₁, hw₁⟩ := by
            rw [← hR']; simp only [Fin.val_succ, hd0, zero_add]; exact hR1
          exact congrArg Subtype.val (hembOdd_inj this)
        rw [h0, h1]; exact hadj_sw
      · obtain ⟨hw1, hR1'⟩ := hgT_emb d.castSucc (by simp [hd0])
        obtain ⟨hw2, hR2'⟩ := hgT_emb d.succ (by simp)
        refine (hodd_adj _ _ hw1 hw2).mpr ?_
        rw [← hR1', ← hR2']
        exact R.adj_getVert_succ (by simp only [Fin.val_castSucc]; have := d.2; omega)
    have hgT0 : gT 0 = sT := by dsimp only [gT]; rfl
    let RT : T.induced.Walk sT (gT ⟨m, by omega⟩) := (walkOfPath gT hgT_adj).copy hgT0 rfl
    have hRT_gv : ∀ d (hd : d ≤ m), RT.getVert d = gT ⟨d, by omega⟩ := fun d hd => by
      dsimp only [RT]; rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert gT hgT_adj d hd]
    have hcp : ∀ {a₁ a₂ b₁ b₂ : {v // v ∈ T.vertices}} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
        (P : T.induced.Walk a₁ b₁), P.IsPath → (P.copy ha1 hb1).IsPath := by
      rintro _ _ _ _ rfl rfl P hP; exact hP
    have hdeg_end : T.induced.degree (gT ⟨m, by omega⟩) = 1 := by
      obtain ⟨hwn, hRm⟩ := hgT_emb ⟨m, by omega⟩ (by simp; omega)
      rw [← hdeg_odd _ hwn, ← hRm, ← hRlen, R.getVert_length]; exact hR.2.2
    refine ⟨m, hadj_sw, gT ⟨m, by omega⟩, RT,
      ⟨⟨hcp hgT0 rfl _ (walkOfPath_isPath gT hgT_inj hgT_adj),
        by dsimp only [RT]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length], hm1,
        by omega, by omega, fun d hd0 hdL => ?_⟩, hdeg_sT, hdeg_end⟩, ?_⟩
    · have hlenRT : RT.length = m := by
        dsimp only [RT]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
      rw [hRT_gv d (by omega)]
      obtain ⟨hwn, hRd⟩ := hgT_emb ⟨d, by omega⟩ (by simp; omega)
      rw [← hdeg_odd _ hwn, ← hRd]; exact hR.1.2.2.2.2.2 d hd0 (by omega)
    · rw [hRT_gv 1 hm1]
      obtain ⟨hwn, hR1'⟩ := hgT_emb ⟨1, by omega⟩ (by simp)
      have : embOdd ⟨gT ⟨1, by omega⟩, hwn⟩ = embOdd ⟨w₁, hw₁⟩ := hR1'.symm.trans hR1
      exact congrArg Subtype.val (hembOdd_inj this)
  -- Helper: lift any non-core ray `IsRayNbr T.induced sT w₁` (`w₁ ∉ C`) to `S.coe`.
  have hT_nonCore_ray_to_S : ∀ (u : S.verts) (hu_deg : 3 ≤ S.coe.degree u)
      (sT : {v // v ∈ T.vertices}) (w₁ : {v // v ∈ T.vertices}) (hw₁ : w₁.1 ∉ C),
      S.coe.Adj u (embOdd ⟨w₁, hw₁⟩) →
      (u.1.1 % 2 = 0 ∨ ∀ hsn : sT.1 ∉ C, u = embOdd ⟨sT, hsn⟩) →
      IsRayNbr T.induced sT w₁ → IsRayNbr S.coe u (embOdd ⟨w₁, hw₁⟩) := by
    intro u hu_deg sT w₁ hw₁ huw hu_case hrayT
    rcases hrayT with ⟨m, _, ℓT, p, hp, hp1⟩
    have hm1 : 1 ≤ m := hp.1.2.2.1
    have hlen_p : p.length = m := hp.1.2.1
    have hnot_ch : ℓT ∉ forkChosenLeaves hw m := by
      intro hmem; rw [forkChosenLeaves_def, Finset.mem_filter] at hmem
      have hcontra : ∀ (idx' : ℕ) (hidx' : idx' < 2 * N) (r : List ℕ) (len : ℕ)
          (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx' 0))
          (hr : rayEndLen T (sources.getD idx' 0) w₀ = some r) (hrlen : r.length = len + 1),
          m = len → ℓT.1 = r.getD len 0 → (∀ j < len, r.getD (j + 1) 0 ∈ C) → False := by
        intro idx' hidx' r len w₀ hw₀ hr hrlen hml hℓr hrC
        have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
        have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx') hw₀V hr
        rcases hpr.1.2 with ⟨ℓr, qr, hqr, hqr1⟩
        have hqr' : IsRay T.induced len qr := by rwa [hrlen, Nat.add_sub_cancel] at hqr
        have hwalk : ∀ d (hd : d ≤ len), (qr.getVert d).1 = r[d]'(by omega) := by
          intro d; induction d using Nat.strongRecOn with
          | ind d ihd =>
            intro hd; match d with
            | 0 =>
              rw [qr.getVert_zero]
              have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
              exact (Option.some.inj h0).symm
            | 1 =>
              rw [hqr1]
              have h1 := hpr.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
              exact (Option.some.inj h1).symm
            | d' + 2 =>
              have hcur := ihd (d' + 1) (by omega) (by omega)
              have hprv := ihd d' (by omega) (by omega)
              have hadj : T.toSimpleGraph.Adj (r[d' + 1]'(by omega)) (qr.getVert (d' + 2)).1 := by
                rw [← hcur]; exact qr.adj_getVert_succ (by have := hqr'.1.2.1; omega)
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx') hw₀V hr
                  (t := d' + 1) (by omega) (by omega) (qr.getVert (d' + 2)).2 hadj with
                  hback | ⟨_, hfwd⟩
              · exfalso
                have hne : qr.getVert d' ≠ qr.getVert (d' + 2) := fun h => by
                  rw [SimpleGraph.Walk.getVert_eq_support_getElem qr (by have := hqr'.1.2.1; omega),
                    SimpleGraph.Walk.getVert_eq_support_getElem qr (by have := hqr'.1.2.1; omega)]
                    at h
                  have := hqr'.1.1.support_nodup.getElem_inj_iff.mp h; omega
                exact hne (Subtype.ext (hprv.trans hback.symm))
              · exact hfwd
        have hℓr_eq : ℓr = ℓT := Subtype.ext (by
          have hlb := hwalk len le_rfl
          have hq_end : qr.getVert len = ℓr := by simpa [hqr'.1.2.1] using qr.getVert_length
          rw [hq_end] at hlb
          rw [hlb, ← List.getD_eq_getElem r 0 (by omega), ← hℓr])
        subst hℓr_eq
        have hp' : IsRay T.induced len p := by rwa [← hml]
        obtain ⟨_, hs_eq⟩ := tree_ray_unique_of_leaf hp' hqr'
        have hpeq : p.copy hs_eq rfl = qr :=
          (hT.uniquePath_eq_of_isPath (by cases hs_eq; exact hp'.1.1)).trans
            (hT.uniquePath_eq_of_isPath hqr'.1.1).symm
        have hr1_eq : w₁ = ⟨w₀, hw₀V⟩ := by
          have := congrArg (fun W => W.getVert 1) hpeq
          rwa [SimpleGraph.Walk.getVert_copy, hp1, hqr1] at this
        have hr1_val : w₁.1 = r.getD 1 0 := by
          have := congrArg Subtype.val hr1_eq
          have h1 := hpr.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
          rw [this, List.getD_eq_getElem r 0 (by omega), Option.some.inj h1]
        exact hw₁ (hr1_val ▸ hrC 0 (by omega))
      rcases hmem.2 with ⟨hma, idx', hidx', hℓe⟩ | ⟨hmb, idx', hidx', hℓe⟩
      · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at idx' hidx'
        exact hcontra idx' hidx' _ a w₀ hw₀ hr hlen hma hℓe (fun j hj => by
          rw [forkWitness_mem_coreVerts_iff hw]; refine ⟨idx' / 2, by omega, ?_⟩
          by_cases hev : idx' % 2 = 0
          · right; left; exact ⟨j, hj, by rw [show 2 * (idx' / 2) = idx' by omega]⟩
          · right; right; right; right; left
            exact ⟨j, hj, by rw [show 2 * (idx' / 2) + 1 = idx' by omega]⟩)
      · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at idx' hidx'
        exact hcontra idx' hidx' _ b w₀ hw₀ hr hlen hmb hℓe (fun j hj => by
          rw [forkWitness_mem_coreVerts_iff hw]; refine ⟨idx' / 2, by omega, ?_⟩
          by_cases hev : idx' % 2 = 0
          · right; right; left; exact ⟨j, hj, by rw [show 2 * (idx' / 2) = idx' by omega]⟩
          · right; right; right; right; right
            exact ⟨j, hj, by rw [show 2 * (idx' / 2) + 1 = idx' by omega]⟩)
    have htail_nc := fork_nonChosen_ray_tail_not_C hT hw hcross_src hp hnot_ch
    have hℓnc : ℓT.1 ∉ C := by
      have := htail_nc p.length (by omega) le_rfl; rwa [p.getVert_length] at this
    let f : Fin (m + 1) → S.verts := fun d =>
      if hd0 : d.1 = 0 then u
      else embOdd ⟨p.getVert d.1, htail_nc d.1 (by omega) (by omega)⟩
    have hf_inj : Function.Injective f := fun d₁ d₂ h => by
      dsimp only [f] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exfalso
        rcases hu_case with hue | huo
        · have := congrArg (fun q : S.verts => q.1.1) h; dsimp only [embOdd] at this; omega
        · by_cases hsC : sT.1 ∈ C
          · have hu_ev : u.1.1 % 2 = 0 := by
              -- If `u = embOdd (p.getVert d₂)`, then `deg u = deg (p.getVert d₂) ≤ 2`!
              exfalso
              have hdeg2 : S.coe.degree u ≤ 2 := by
                rw [h, hdeg_odd]
                by_cases hlast : d₂.1 = m
                · rw [hlast, ← hlen_p, p.getVert_length]; have := hp.2.2; omega
                · have := hp.1.2.2.2.2.2 d₂.1 (by omega) (by omega); omega
              omega
            have := congrArg (fun q : S.verts => q.1.1) h; dsimp only [embOdd] at this; omega
          · rw [huo hsC] at h
            have hst : p.getVert 0 = p.getVert d₂.1 :=
              p.getVert_zero.trans (congrArg Subtype.val (hembOdd_inj h))
            rw [SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.zero_le _),
              SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hst
            have := hp.1.1.support_nodup.getElem_inj_iff.mp hst; omega
      · exfalso
        rcases hu_case with hue | huo
        · have := congrArg (fun q : S.verts => q.1.1) h; dsimp only [embOdd] at this; omega
        · have hdeg2 : S.coe.degree u ≤ 2 := by
            rw [← h, hdeg_odd]
            by_cases hlast : d₁.1 = m
            · rw [hlast, ← hlen_p, p.getVert_length]; have := hp.2.2; omega
            · have := hp.1.2.2.2.2.2 d₁.1 (by omega) (by omega); omega
          omega
      · have he := congrArg Subtype.val (hembOdd_inj h)
        dsimp only at he
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he
        exact Fin.ext (hp.1.1.support_nodup.getElem_inj_iff.mp he)
    have hf_adj : ∀ d : Fin m, S.coe.Adj (f d.castSucc) (f d.succ) := fun d => by
      dsimp only [f]
      by_cases hd0 : d.1 = 0
      · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ, show ¬(0 + 1 = 0) by omega]
        have heq1 : embOdd ⟨p.getVert 1, htail_nc 1 (by omega) (by omega)⟩ =
            embOdd ⟨w₁, hw₁⟩ := congrArg embOdd (Subtype.ext hp1)
        rwa [heq1]
      · simp only [Fin.val_castSucc, hd0, ↓reduceDIte, Fin.val_succ, show ¬(d.1 + 1 = 0) by omega]
        exact (hodd_adj _ _ _ _).mp (p.adj_getVert_succ (by omega))
    have hf0 : f 0 = u := by dsimp only [f]; rfl
    have hfm : f ⟨m, by omega⟩ = embOdd ⟨ℓT, hℓnc⟩ := by
      dsimp only [f]; simp only [show ¬(m = 0) by omega, ↓reduceDIte]
      exact congrArg embOdd (Subtype.ext (by simpa [hlen_p] using p.getVert_length))
    let R : S.coe.Walk u (embOdd ⟨ℓT, hℓnc⟩) := (walkOfPath f hf_adj).copy hf0 hfm
    have hR_gv : ∀ d (hd : d ≤ m), R.getVert d = f ⟨d, by omega⟩ := fun d hd => by
      dsimp only [R]; rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj d hd]
    have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (ha1 : a₁ = a₂) (hb1 : b₁ = b₂)
        (P : S.coe.Walk a₁ b₁), P.IsPath → (P.copy ha1 hb1).IsPath := by
      rintro _ _ _ _ rfl rfl P hP; exact hP
    refine ⟨m, huw, embOdd ⟨ℓT, hℓnc⟩, R,
      ⟨⟨hcp hf0 hfm _ (walkOfPath_isPath f hf_inj hf_adj),
        by dsimp only [R]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length], hm1,
        by omega, by rw [hdeg_odd]; have := hp.2.2; omega, fun d hd0 hdL => ?_⟩,
        hu_deg, by rw [hdeg_odd]; exact hp.2.2⟩, ?_⟩
    · have hRlen : R.length = m := by
        dsimp only [R]; rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
      have hfd : f ⟨d, by omega⟩ = embOdd ⟨p.getVert d, htail_nc d (by omega) (by omega)⟩ := by
        dsimp only [f]; simp [show d ≠ 0 by omega]
      rw [hR_gv d (by omega), hfd, hdeg_odd]
      exact hp.1.2.2.2.2.2 d hd0 (by omega)
    · rw [hR_gv 1 hm1]; dsimp only [f]
      simp only [Nat.one_ne_zero, ↓reduceDIte]
      exact congrArg embOdd (Subtype.ext hp1)
  -- **Exact `degl` preservation for EVERY odd source `embOdd s₀` (`s₀ ∉ C`, `3 ≤ deg s₀`)!**
  have hdegl_odd_eq : ∀ (s₀ : {v // v ∈ T.vertices}) (hs₀ : s₀.1 ∉ C),
      3 ≤ T.induced.degree s₀ →
      degl S.coe (embOdd ⟨s₀, hs₀⟩) = degl T.induced s₀ := by
    intro s₀ hs₀ hdeg3
    simp only [degl_def]
    have hs_deg3 : 3 ≤ S.coe.degree (embOdd ⟨s₀, hs₀⟩) := by rw [hdeg_odd]; exact hdeg3
    have hodd_ray : ∀ w ∈ rayNbrs S.coe (embOdd ⟨s₀, hs₀⟩), w.1.1 % 2 = 1 := fun w hw => by
      rw [mem_rayNbrs_iff_local] at hw
      by_contra hev
      have hev' : w.1.1 % 2 = 0 := by omega
      obtain ⟨idx, rfl, _⟩ := hev_adj_odd_is_z w (embOdd ⟨s₀, hs₀⟩) hev'
        (by dsimp only [embOdd]; omega) hw.1.symm
      rcases hw.2 with ⟨m, _, ℓ, R, hR, hR1⟩
      have hm1 : 1 ≤ m := hR.1.2.2.1
      have hlenR : R.length = m := hR.1.2.1
      have hdeg_z := (hz_sp idx).2.2.1
      by_cases hm : m = 1
      · have h1 : S.coe.degree (z idx) = 1 := by
          have h' : R.getVert 1 = ℓ := by rw [← hm, ← hlenR, R.getVert_length]
          rw [← hR1, h']; exact hR.2.2
        omega
      · have h2 := hR.1.2.2.2.2.2 1 (by omega) (by omega); rw [hR1] at h2; omega
    refine Finset.card_bij (fun w hw => (hodd_is_emb w (hodd_ray w hw)).choose)
      (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun wT hwT => ?_)
    · have hwo := hodd_ray w hw
      rw [mem_rayNbrs_iff_local] at hw ⊢
      obtain ⟨hwn, hw_eq⟩ := (hodd_is_emb w hwo).choose_spec
      have hadjT : T.induced.Adj s₀ (hodd_is_emb w hwo).choose :=
        (hodd_adj s₀ _ hs₀ hwn).mpr (hw_eq ▸ hw.1)
      refine ⟨hadjT, hS_odd_ray_to_T (embOdd ⟨s₀, hs₀⟩) s₀ hdeg3 _ hwn hadjT
        (fun w' hwn' hEq => by subst hEq; rfl) (hw_eq ▸ hw.2)⟩
    · have h1 := (hodd_is_emb w₁ (hodd_ray w₁ hw₁)).choose_spec.2
      have h2 := (hodd_is_emb w₂ (hodd_ray w₂ hw₂)).choose_spec.2
      exact h1.trans ((congrArg embOdd (Subtype.ext heq)).trans h2.symm)
    · rw [mem_rayNbrs_iff_local] at hwT
      have hwT_nc : wT.1 ∉ C := fun hC => by
        have hsrc := hcross_src s₀.1 wT.1 s₀.2 hs₀ hC hwT.1
        have hdeg_w : 3 ≤ T.induced.degree wT := (hw.hsrc_fork wT.1 hsrc).2.2.1
        rcases hwT.2 with ⟨m, _, ℓ, p, hp, hp1⟩
        have hm1 : 1 ≤ m := hp.1.2.2.1
        have hlenp : p.length = m := hp.1.2.1
        by_cases hm : m = 1
        · have h1 : T.induced.degree wT = 1 := by
            have h' : p.getVert 1 = ℓ := by rw [← hm, ← hlenp, p.getVert_length]
            rw [← hp1, h']; exact hp.2.2
          omega
        · have h2 := hp.1.2.2.2.2.2 1 (by omega) (by omega); rw [hp1] at h2; omega
      have hadjS := (hodd_adj s₀ wT hs₀ hwT_nc).mp hwT.1
      refine ⟨embOdd ⟨wT, hwT_nc⟩, mem_rayNbrs_iff_local.mpr
        ⟨hadjS,
          hT_nonCore_ray_to_S _ hs_deg3 s₀ wT hwT_nc hadjS (Or.inr fun _ => rfl) hwT.2⟩, ?_⟩
      have h2 := (hodd_is_emb (embOdd ⟨wT, hwT_nc⟩) (by dsimp only [embOdd]; omega)).choose_spec.2
      exact congrArg Subtype.val (hembOdd_inj h2.symm)
  -- **Exact `degl` formula for EVERY even source `z idx` (`idx : Fin (2 * N)`)!**
  have hdegl_even_eq : ∀ v : Fin N,
      (xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
        xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩ →
        degl S.coe (z ⟨2 * v.1, by omega⟩) =
          degl T.induced ⟨sources.getD (2 * v.1) 0, forkSource_mem_T hw (by omega)⟩ ∧
        degl S.coe (z ⟨2 * v.1 + 1, by omega⟩) =
          degl T.induced ⟨sources.getD (2 * v.1 + 1) 0, forkSource_mem_T hw (by omega)⟩) ∧
      (xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩ ∧
        xB ⟨2 * v.1 + 1, by omega⟩ ≠ z ⟨2 * v.1 + 1, by omega⟩ →
        degl S.coe (z ⟨2 * v.1, by omega⟩) =
          degl T.induced ⟨sources.getD (2 * v.1) 0, forkSource_mem_T hw (by omega)⟩ + 1) := by
    -- First compute: for ANY `idx : Fin (2 * N)`, the number of ODD ray neighbours of `z idx` in
    -- `S` equals `degl T.induced (sources[idx]) - 2`!
    have hodd_ray_card : ∀ idx : Fin (2 * N),
        ((rayNbrs S.coe (z idx)).filter (fun w => w.1.1 % 2 = 1)).card + 2 =
          degl T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ := by
      intro idx
      let sT : {u // u ∈ T.vertices} := ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩
      have hs_deg3 : 3 ≤ T.induced.degree sT := by
        have hm : sT.1 ∈ sources := by
          dsimp only [sT]; rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2)]
          exact List.getElem_mem _
        exact (hw.hsrc_fork _ hm).2.2.1
      -- The two core ray neighbours of `sT` are `wA` and `wB` (distinct)!
      obtain ⟨wA, hwA, hrA, hlenA⟩ := hw.hrayA_at idx.1 idx.2
      obtain ⟨wB, hwB, hrB, hlenB, hAB_ne⟩ := hw.hrayB_at idx.1 idx.2
      have hwAV := ((mem_treeNbrs_iff T _ _).mp hwA).1
      have hwBV := ((mem_treeNbrs_iff T _ _).mp hwB).1
      have hprA := rayEndLen_eq_some_props hT sT.2 hwAV hrA
      have hprB := rayEndLen_eq_some_props hT sT.2 hwBV hrB
      have hwA_ray : IsRayNbr T.induced sT ⟨wA, hwAV⟩ :=
        ⟨_, ((mem_treeNbrs_iff T _ _).mp hwA).2, hprA.1.2⟩
      have hwB_ray : IsRayNbr T.induced sT ⟨wB, hwBV⟩ :=
        ⟨_, ((mem_treeNbrs_iff T _ _).mp hwB).2, hprB.1.2⟩
      have hwA_ne_wB : (⟨wA, hwAV⟩ : {u // u ∈ T.vertices}) ≠ ⟨wB, hwBV⟩ := fun heq => by
        have hv : wA = wB := congrArg Subtype.val heq
        rw [hv] at hrA; exact hAB_ne (Option.some.inj (hrB.symm.trans hrA))
      have hwA_C : wA ∈ C := by
        have h1 := hprA.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
        have hget : (raysA.getD idx.1 []).getD 1 0 = wA := by
          rw [List.getD_eq_getElem _ 0 (by omega), Option.some.inj h1]
        rw [← hget, forkWitness_mem_coreVerts_iff hw]; refine ⟨idx.1 / 2, by omega, ?_⟩
        by_cases hev : idx.1 % 2 = 0
        · right; left; exact ⟨0, ha, by rw [show 2 * (idx.1 / 2) = idx.1 by omega]⟩
        · right; right; right; right; left
          exact ⟨0, ha, by rw [show 2 * (idx.1 / 2) + 1 = idx.1 by omega]⟩
      have hwB_C : wB ∈ C := by
        have h1 := hprB.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
        have hget : (raysB.getD idx.1 []).getD 1 0 = wB := by
          rw [List.getD_eq_getElem _ 0 (by omega), Option.some.inj h1]
        rw [← hget, forkWitness_mem_coreVerts_iff hw]; refine ⟨idx.1 / 2, by omega, ?_⟩
        by_cases hev : idx.1 % 2 = 0
        · right; right; left; exact ⟨0, hb, by rw [show 2 * (idx.1 / 2) = idx.1 by omega]⟩
        · right; right; right; right; right
          exact ⟨0, hb, by rw [show 2 * (idx.1 / 2) + 1 = idx.1 by omega]⟩
      -- Every core ray neighbour of `sT` is EITHER `⟨wA, hwAV⟩` OR `⟨wB, hwBV⟩`!
      have hcore_ray_eq : (rayNbrs T.induced sT).filter (fun w => w.1 ∈ C) =
          {⟨wA, hwAV⟩, ⟨wB, hwBV⟩} := by
        ext w; simp only [Finset.mem_filter, mem_rayNbrs_iff_local,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hadj, hray⟩, hwC⟩
          -- `w ∈ C` and `w` is a ray neighbour of `sT = sources[idx]` -> `w ∉ sources` ->
          -- `w` lies on some chosen ray `raysA[idx']` or `raysB[idx']`; by
          -- `rayEndLen_tail_nbr_cases`, its degree `≥ 3` neighbour `sT` is `sources[idx']`!
          rcases (forkWitness_mem_coreVerts_iff hw w.1).mp hwC with
            ⟨u, hu, h1 | ⟨t, ht, h2⟩ | ⟨t, ht, h3⟩ | h4 | ⟨t, ht, h5⟩ | ⟨t, ht, h6⟩⟩
          · exfalso; have hdeg_w : 3 ≤ T.induced.degree w := by
              rw [forkCoreVerts_deg_ge3_iff hT hw hwC, h1,
                List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
              exact List.getElem_mem _
            rcases hray with ⟨m, _, ℓ, p, hp, hp1⟩
            have hm1 : 1 ≤ m := hp.1.2.2.1; have hlp := hp.1.2.1
            by_cases hm : m = 1
            · have : T.induced.degree w = 1 := by
                have h' : p.getVert 1 = ℓ := by rw [← hm, ← hlp, p.getVert_length]
                rw [← hp1, h']; exact hp.2.2
              omega
            · have := hp.1.2.2.2.2.2 1 (by omega) (by omega); rw [hp1] at this; omega
          · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * u) (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            rw [List.getD_eq_getElem _ 0 (by omega)] at h2
            have hadj' : T.toSimpleGraph.Adj w.1 sT.1 := hadj.symm
            rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                (t := t + 1) (by omega) (by omega) sT.2
                (h2 ▸ hadj') with hback | ⟨_, hfwd⟩
            · by_cases ht0 : t = 0
              · subst ht0
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hs_eq : sources.getD idx.1 0 = sources.getD (2 * u) 0 :=
                  hback.trans (Option.some.inj h0)
                rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2),
                  List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hs_eq
                have hi : idx.1 = 2 * u := hw.hsrc_nodup.getElem_inj_iff.mp hs_eq
                left; apply Subtype.ext; dsimp only
                have h1' := hprA.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1'
                rw [← List.getD_eq_getElem _ 0 (by omega), ← hi,
                  List.getD_eq_getElem _ 0 (by omega)] at h2
                exact h2.trans (Option.some.inj h1')
              · exfalso
                exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                  hs_deg3 (by omega) (by omega) hback.symm
            · exfalso
              exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                hs_deg3 (by omega) (by omega) hfwd.symm
          · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * u) (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            rw [List.getD_eq_getElem _ 0 (by omega)] at h3
            have hadj' : T.toSimpleGraph.Adj w.1 sT.1 := hadj.symm
            rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                (t := t + 1) (by omega) (by omega) sT.2
                (h3 ▸ hadj') with hback | ⟨_, hfwd⟩
            · by_cases ht0 : t = 0
              · subst ht0
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hs_eq : sources.getD idx.1 0 = sources.getD (2 * u) 0 :=
                  hback.trans (Option.some.inj h0)
                rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2),
                  List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hs_eq
                have hi : idx.1 = 2 * u := hw.hsrc_nodup.getElem_inj_iff.mp hs_eq
                right; apply Subtype.ext; dsimp only
                have h1' := hprB.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1'
                rw [← List.getD_eq_getElem _ 0 (by omega), ← hi,
                  List.getD_eq_getElem _ 0 (by omega)] at h3
                exact h3.trans (Option.some.inj h1')
              · exfalso
                exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                  hs_deg3 (by omega) (by omega) hback.symm
            · exfalso
              exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                hs_deg3 (by omega) (by omega) hfwd.symm
          · exfalso; have hdeg_w : 3 ≤ T.induced.degree w := by
              rw [forkCoreVerts_deg_ge3_iff hT hw hwC, h4,
                List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
              exact List.getElem_mem _
            rcases hray with ⟨m, _, ℓ, p, hp, hp1⟩
            have hm1 : 1 ≤ m := hp.1.2.2.1; have hlp := hp.1.2.1
            by_cases hm : m = 1
            · have : T.induced.degree w = 1 := by
                have h' : p.getVert 1 = ℓ := by rw [← hm, ← hlp, p.getVert_length]
                rw [← hp1, h']; exact hp.2.2
              omega
            · have := hp.1.2.2.2.2.2 1 (by omega) (by omega); rw [hp1] at this; omega
          · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * u + 1) (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            rw [List.getD_eq_getElem _ 0 (by omega)] at h5
            have hadj' : T.toSimpleGraph.Adj w.1 sT.1 := hadj.symm
            rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                (t := t + 1) (by omega) (by omega) sT.2
                (h5 ▸ hadj') with hback | ⟨_, hfwd⟩
            · by_cases ht0 : t = 0
              · subst ht0
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hs_eq : sources.getD idx.1 0 = sources.getD (2 * u + 1) 0 :=
                  hback.trans (Option.some.inj h0)
                rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2),
                  List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hs_eq
                have hi : idx.1 = 2 * u + 1 := hw.hsrc_nodup.getElem_inj_iff.mp hs_eq
                left; apply Subtype.ext; dsimp only
                have h1' := hprA.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1'
                rw [← List.getD_eq_getElem _ 0 (by omega), ← hi,
                  List.getD_eq_getElem _ 0 (by omega)] at h5
                exact h5.trans (Option.some.inj h1')
              · exfalso
                exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                  hs_deg3 (by omega) (by omega) hback.symm
            · exfalso
              exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                hs_deg3 (by omega) (by omega) hfwd.symm
          · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * u + 1) (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            rw [List.getD_eq_getElem _ 0 (by omega)] at h6
            have hadj' : T.toSimpleGraph.Adj w.1 sT.1 := hadj.symm
            rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                (t := t + 1) (by omega) (by omega) sT.2
                (h6 ▸ hadj') with hback | ⟨_, hfwd⟩
            · by_cases ht0 : t = 0
              · subst ht0
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hs_eq : sources.getD idx.1 0 = sources.getD (2 * u + 1) 0 :=
                  hback.trans (Option.some.inj h0)
                rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2),
                  List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hs_eq
                have hi : idx.1 = 2 * u + 1 := hw.hsrc_nodup.getElem_inj_iff.mp hs_eq
                right; apply Subtype.ext; dsimp only
                have h1' := hprB.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1'
                rw [← List.getD_eq_getElem _ 0 (by omega), ← hi,
                  List.getD_eq_getElem _ 0 (by omega)] at h6
                exact h6.trans (Option.some.inj h1')
              · exfalso
                exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                  hs_deg3 (by omega) (by omega) hback.symm
            · exfalso
              exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V sT.2 hr
                hs_deg3 (by omega) (by omega) hfwd.symm
        · rintro (rfl | rfl)
          · exact ⟨⟨((mem_treeNbrs_iff T _ _).mp hwA).2, hwA_ray⟩, hwA_C⟩
          · exact ⟨⟨((mem_treeNbrs_iff T _ _).mp hwB).2, hwB_ray⟩, hwB_C⟩
      -- Biject `((rayNbrs S.coe (z idx)).filter odd)` with `((rayNbrs T.induced sT).filter (∉ C))`!
      have hbij : ((rayNbrs S.coe (z idx)).filter (fun w => w.1.1 % 2 = 1)).card =
          ((rayNbrs T.induced sT).filter (fun w => w.1 ∉ C)).card := by
        refine Finset.card_bij
          (fun w hwm => (hodd_is_emb w (Finset.mem_filter.mp hwm).2).choose)
          (fun w hwm => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun wT hwT => ?_)
        · rw [Finset.mem_filter] at hwm ⊢
          rw [mem_rayNbrs_iff_local] at hwm ⊢
          obtain ⟨hwn, hw_eq⟩ := (hodd_is_emb w hwm.2).choose_spec
          obtain ⟨idx', hidx'_eq, hadjT⟩ :=
            hev_adj_odd_is_z (z idx) w (hz_sp idx).1 hwm.2 hwm.1.1
          have hi := hz_inj hidx'_eq; subst hi
          have hval_div : w.1.1 / 2 = (hodd_is_emb w hwm.2).choose.1 := by
            have := congrArg (fun q : S.verts => q.1.1) hw_eq; dsimp only [embOdd] at this; omega
          have hadjT' : T.induced.Adj sT (hodd_is_emb w hwm.2).choose := by
            change T.toSimpleGraph.Adj (sources.getD idx.1 0) (hodd_is_emb w hwm.2).choose.1
            rw [← hval_div]; exact hadjT.symm
          refine ⟨⟨hadjT', hS_odd_ray_to_T (z idx) sT hs_deg3 _ hwn hadjT'
            (fun w' hwn' hEq => absurd (hEq ▸ forkSource_mem_C hw idx.2) hwn')
            (hw_eq ▸ hwm.1.2)⟩, hwn⟩
        · have h1 := (hodd_is_emb w₁ (Finset.mem_filter.mp hw₁).2).choose_spec.2
          have h2 := (hodd_is_emb w₂ (Finset.mem_filter.mp hw₂).2).choose_spec.2
          exact h1.trans ((congrArg embOdd (Subtype.ext heq)).trans h2.symm)
        · rw [Finset.mem_filter, mem_rayNbrs_iff_local] at hwT
          have hsC := forkSource_mem_C hw idx.2
          have hsp := rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain wT.2 hwT.2 hsC hwT.1.1.symm
          let g := rainbow_crossTarget hspec ⟨eIso⟩ hRain wT.2 hwT.2 hsC hwT.1.1.symm
          let u₀ : S.verts := ⟨⟨2 * g.1, hsp.2.choose_spec.choose⟩,
            S.edge_vert hsp.2.choose_spec.choose_spec.symm⟩
          have hu₀_adj : S.coe.Adj u₀ (embOdd ⟨wT, hwT.2⟩) := by
            change S.Adj u₀.1 (embOdd ⟨wT, hwT.2⟩).1
            convert hsp.2.choose_spec.choose_spec.symm
          have hu₀_col : col u₀ = forkSourceColor idx.1 := by
            dsimp only [col, u₀]
            rw [Nat.mul_div_right g.1 (by omega), hsp.1, forkSource_coreVal hw hspec idx.2]
          have hu₀_eq : u₀ = z idx := huniv_nonCore idx wT hwT.2 hwT.1.1.symm u₀
            (by dsimp only [u₀]; omega) hu₀_col ⟨embOdd ⟨wT, hwT.2⟩, rfl, hu₀_adj⟩
          rw [hu₀_eq] at hu₀_adj
          refine ⟨embOdd ⟨wT, hwT.2⟩, Finset.mem_filter.mpr ⟨mem_rayNbrs_iff_local.mpr
            ⟨hu₀_adj,
              hT_nonCore_ray_to_S (z idx) (hz_sp idx).2.2.1 sT wT hwT.2 hu₀_adj
                (Or.inl (hz_sp idx).1) hwT.1.2⟩, by dsimp only [embOdd]; omega⟩, ?_⟩
          have h2 :=
            (hodd_is_emb (embOdd ⟨wT, hwT.2⟩) (by dsimp only [embOdd]; omega)).choose_spec.2
          exact congrArg Subtype.val (hembOdd_inj h2.symm)
      have hspT := Finset.card_filter_add_card_filter_not (s := rayNbrs T.induced sT)
        (p := fun w : {u // u ∈ T.vertices} => w.1 ∈ C)
      rw [hcore_ray_eq, Finset.card_pair hwA_ne_wB] at hspT
      dsimp only [sT] at hspT hbij; simp only [degl_def]; omega
    -- Now compute the EVEN ray neighbours of `z (2v)` and `z (2v + 1)` under each orientation!
    have h2a : 2 * (2 * k * (2 * k)) * (a - 1) =
        (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (a - 1) := by ring
    have h2b : 2 * (2 * k * (2 * k)) * (b - 1) =
        (2 * k * (2 * k)) * (b - 1) + (2 * k * (2 * k)) * (b - 1) := by ring
    intro v
    obtain ⟨RS, hRS, hRScol⟩ := (hR_all v).1
    obtain ⟨RM, hRM, hRMcol⟩ := (hR_all v).2.1
    obtain ⟨RL, hRL, hRLcol⟩ := (hR_all v).2.2
    obtain ⟨W, hWp, hWlen, hWcol, hWdeg2⟩ := hB_unbroken v
    have hRS1_col : col (RS.getVert 1) = (if a = 1 then forkMid k a b 0 v.1
        else forkSInt k a v.1 1) := by
      have := (hRScol 1 ha).2
      by_cases ha1 : a = 1
      · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
      · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
        exact this
    have hRM1_col : col (RM.getVert 1) = (if b = 1 then forkMid k a b 1 v.1
        else forkMInt k a b v.1 1) := by
      have := (hRMcol 1 hb).2
      by_cases hb1 : b = 1
      · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
      · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
        exact this
    have hRL1_col : col (RL.getVert 1) = (if b = 1 then forkMid k a b 2 v.1
        else forkLInt k a b v.1 1) := by
      have := (hRLcol 1 hb).2
      by_cases hb1 : b = 1
      · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
      · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
        exact this
    have hRS_ne_RM : RS.getVert 1 ≠ RM.getVert 1 := fun h => by
      have hc := congrArg col h; rw [hRS1_col, hRM1_col] at hc
      split_ifs at hc with h1 h2 h2
      · have := ((forkMid_eq_iff hk v.2 v.2 (by omega) (by omega)).mp hc).1; omega
      · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v.1)
        have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).2; omega
      · have := (forkSInt_bounds v.2 le_rfl (by omega : 1 < a)).2
        have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v.1); omega
      · have := (forkSInt_bounds v.2 le_rfl (by omega : 1 < a)).2
        have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).1; omega
    have hRS1_ray : RS.getVert 1 ∈ (rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)).filter
        (fun w => ¬w.1.1 % 2 = 1) := by
      rw [Finset.mem_filter, mem_rayNbrs_iff_local]
      have hadj : S.coe.Adj (z ⟨2 * v.1, by omega⟩) (RS.getVert 1) := by
        have := RS.adj_getVert_succ (i := 0) (by have := hRS.1.2.1; omega)
        rwa [RS.getVert_zero] at this
      exact ⟨⟨hadj, ⟨a, hadj, leafS v, RS, hRS, rfl⟩⟩, by have := (hRScol 1 ha).1; omega⟩
    have hRM1_ray : RM.getVert 1 ∈ (rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)).filter
        (fun w => ¬w.1.1 % 2 = 1) := by
      rw [Finset.mem_filter, mem_rayNbrs_iff_local]
      have hadj : S.coe.Adj (z ⟨2 * v.1, by omega⟩) (RM.getVert 1) := by
        have := RM.adj_getVert_succ (i := 0) (by have := hRM.1.2.1; omega)
        rwa [RM.getVert_zero] at this
      exact ⟨⟨hadj, ⟨b, hadj, leafM v, RM, hRM, rfl⟩⟩, by have := (hRMcol 1 hb).1; omega⟩
    have hRL1_ray : RL.getVert 1 ∈ (rayNbrs S.coe (z ⟨2 * v.1 + 1, by omega⟩)).filter
        (fun w => ¬w.1.1 % 2 = 1) := by
      rw [Finset.mem_filter, mem_rayNbrs_iff_local]
      have hadj : S.coe.Adj (z ⟨2 * v.1 + 1, by omega⟩) (RL.getVert 1) := by
        have := RL.adj_getVert_succ (i := 0) (by have := hRL.1.2.1; omega)
        rwa [RL.getVert_zero] at this
      exact ⟨⟨hadj, ⟨b, hadj, leafL v, RL, hRL, rfl⟩⟩, by have := (hRLcol 1 hb).1; omega⟩
    -- Even neighbours of `z (2v)` / `z (2v+1)` match `RS`/`RM`/`E_v^a` or `RL`/`E_v^a`.
    have hcol_z2v : col (z ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
      have hsp := (hz_sp ⟨2 * v.1, by omega⟩).2.1
      dsimp only [col]; dsimp only at hsp; rw [hsp]; simp only [forkSourceColor_def]
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
    have hcol_z2v1 : col (z ⟨2 * v.1 + 1, by omega⟩) = forkV2 v.1 := by
      have hsp := (hz_sp ⟨2 * v.1 + 1, by omega⟩).2.1
      dsimp only [col]; dsimp only at hsp; rw [hsp]; simp only [forkSourceColor_def]
      simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * v.1 + 1) / 2 = v.1 by omega]
    have hcp_r : ∀ {a₁ a₂ b₁ : S.verts} (he : a₁ = a₂) (P : S.coe.Walk a₁ b₁),
        IsRay S.coe a P → IsRay S.coe a (P.copy he rfl) := by rintro _ _ _ rfl P hP; exact hP
    constructor
    · rintro ⟨h21, h20⟩
      -- Orientation 0: `z (2v)` has ONLY `{RS.getVert 1, RM.getVert 1}` as even neighbours;
      -- `z (2v+1)` has ONLY `{RL.getVert 1, W.getVert 1}` as even ray neighbours!
      have hev_2v : ((rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)).filter (fun w => ¬w.1.1 % 2 = 1)) =
          {RS.getVert 1, RM.getVert 1} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw_mem
          have hwf := Finset.mem_filter.mp hw_mem
          have hadj := (mem_rayNbrs_iff_local.mp hwf.1).1
          rcases fork_even_adj_char hw hspec hcross_src hx hpat (hz_sp _).1 hadj with
            ⟨hw_ev, hq1, hq2, hqadj⟩ | ⟨hwo, _⟩
          · have hqadj' : Q.toSimpleGraph.Adj (forkV1 v.1) (col w) := by
              change Q.toSimpleGraph.Adj (col (z ⟨2 * v.1, by omega⟩)) (col w) at hqadj
              rwa [hcol_z2v] at hqadj
            obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
            rcases forkQ_adj_forkV1 ha hb v.2 hqadj' with hqS | hqM | hqB
            · left
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1, by omega⟩, RS.getVert 1)
                ⟨(hz_sp _).1, (hRScol 1 ha).1, rfl, hRS1_col.trans hqS.symm, by
                  have := RS.adj_getVert_succ (i := 0) (by have := hRS.1.2.1; omega)
                  rwa [RS.getVert_zero] at this⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
            · right
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1, by omega⟩, RM.getVert 1)
                ⟨(hz_sp _).1, (hRMcol 1 hb).1, rfl, hRM1_col.trans hqM.symm, by
                  have := RM.adj_getVert_succ (i := 0) (by have := hRM.1.2.1; omega)
                  rwa [RM.getVert_zero] at this⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
            · exfalso
              have hW_end : W.getVert a = xB ⟨2 * v.1, by omega⟩ := by
                simpa [hWlen] using W.getVert_length
              have hadjB : S.coe.Adj (xB ⟨2 * v.1, by omega⟩) (W.getVert (a - 1)) := by
                have := (W.adj_getVert_succ (i := a - 1) (by omega)).symm
                rwa [show a - 1 + 1 = a by omega, hW_end] at this
              have hcol_prev : col (W.getVert (a - 1)) = col w := by
                rw [hqB]; have := (hWcol (a - 1) (by omega)).2
                by_cases ha1 : a = 1
                · simp only [ha1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
                · simp only [ha1, show a - 1 ≠ 0 by omega, show a - 1 < a by omega,
                    ↓reduceIte] at this ⊢; exact this
              have hcol_x : col (xB ⟨2 * v.1, by omega⟩) = col (z ⟨2 * v.1, by omega⟩) :=
                (hxB_sub ⟨2 * v.1, by omega⟩).2.1.trans (hz_sp ⟨2 * v.1, by omega⟩).2.1.symm
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (xB ⟨2 * v.1, by omega⟩, W.getVert (a - 1))
                ⟨(hxB_sub _).1, (hWcol (a - 1) (by omega)).1, hcol_x, hcol_prev, hadjB⟩
              exact h20 (congrArg Prod.fst (h1.trans h2.symm)).symm
          · exact absurd hwo hwf.2
        · rintro (rfl | rfl); exacts [hRS1_ray, hRM1_ray]
      have hW_ray : IsRay S.coe a (W.copy h21 rfl) :=
        hcp_r h21 W ⟨⟨hWp, hWlen, ha,
          by have := h21 ▸ (hz_sp ⟨2 * v.1 + 1, by omega⟩).2.2.1; omega,
          by have := hxB_deg1 ⟨2 * v.1, by omega⟩ h20; omega,
          fun d h0 hL => hWdeg2 d h0 (by omega)⟩,
          h21 ▸ (hz_sp _).2.2.1, hxB_deg1 ⟨2 * v.1, by omega⟩ h20⟩
      have hadjW1 : S.coe.Adj (z ⟨2 * v.1 + 1, by omega⟩) (W.getVert 1) := by
        have h0 : S.coe.Adj (xB ⟨2 * v.1 + 1, by omega⟩) (W.getVert 1) := by
          have := W.adj_getVert_succ (i := 0) (by omega)
          rwa [W.getVert_zero] at this
        exact h21 ▸ h0
      have hW1_ray : W.getVert 1 ∈ (rayNbrs S.coe (z ⟨2 * v.1 + 1, by omega⟩)).filter
          (fun w => ¬w.1.1 % 2 = 1) := by
        rw [Finset.mem_filter, mem_rayNbrs_iff_local]
        exact ⟨⟨hadjW1, ⟨a, hadjW1, xB ⟨2 * v.1, by omega⟩, W.copy h21 rfl, hW_ray,
          by rw [SimpleGraph.Walk.getVert_copy]⟩⟩, by have := (hWcol 1 ha).1; omega⟩
      have hRL_ne_W : RL.getVert 1 ≠ W.getVert 1 := fun h => by
        have hc : col (RL.getVert 1) = col (W.getVert 1) := congrArg col h
        rw [hRL1_col] at hc
        have hW1c := (hWcol 1 ha).2
        dsimp only at hW1c; dsimp only [col] at hc; rw [hW1c] at hc
        by_cases ha1 : a = 1
        · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at hc
          have hV1 := forkV1_lt v.2
          split_ifs at hc with hb1
          · have := forkMid_ge (k := k) (a := 1) (b := b) (c := 2) (v := v.1); omega
          · have := (forkLInt_bounds (a := 1) v.2 le_rfl (by omega : 1 < b)).1; omega
        · simp only [show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at hc
          have hBb := forkBInt_bounds (b := b) v.2 le_rfl (by omega : 1 < a)
          split_ifs at hc with hb1
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v.1); omega
          · have := (forkLInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).1; omega
      have hev_2v1 :
          ((rayNbrs S.coe (z ⟨2 * v.1 + 1, by omega⟩)).filter (fun w => ¬w.1.1 % 2 = 1)) =
          {RL.getVert 1, W.getVert 1} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw_mem
          have hwf := Finset.mem_filter.mp hw_mem
          have hadj := (mem_rayNbrs_iff_local.mp hwf.1).1
          rcases fork_even_adj_char hw hspec hcross_src hx hpat (hz_sp _).1 hadj with
            ⟨hw_ev, hq1, hq2, hqadj⟩ | ⟨hwo, _⟩
          · have hqadj' : Q.toSimpleGraph.Adj (forkV2 v.1) (col w) := by
              change Q.toSimpleGraph.Adj (col (z ⟨2 * v.1 + 1, by omega⟩)) (col w) at hqadj
              rwa [hcol_z2v1] at hqadj
            obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
            rcases forkQ_adj_forkV2 ha hb v.2 hqadj' with hqB | hqL
            · right
              have hcol_W1 : col (W.getVert 1) = col w := by
                rw [hqB]; have := (hWcol 1 ha).2
                by_cases ha1 : a = 1
                · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢
                  exact this
                · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega,
                    ↓reduceIte] at this ⊢; exact this
              have h1 := huniq (z ⟨2 * v.1 + 1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1 + 1, by omega⟩, W.getVert 1)
                ⟨(hz_sp _).1, (hWcol 1 ha).1, rfl, hcol_W1, hadjW1⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
            · left
              have h1 := huniq (z ⟨2 * v.1 + 1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1 + 1, by omega⟩, RL.getVert 1)
                ⟨(hz_sp _).1, (hRLcol 1 hb).1, rfl, hRL1_col.trans hqL.symm, by
                  have := RL.adj_getVert_succ (i := 0) (by have := hRL.1.2.1; omega)
                  rwa [RL.getVert_zero] at this⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
          · exact absurd hwo hwf.2
        · rintro (rfl | rfl); exacts [hRL1_ray, hW1_ray]
      have hsp0 := Finset.card_filter_add_card_filter_not
        (s := rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)) (p := fun w : S.verts => w.1.1 % 2 = 1)
      have hsp1 := Finset.card_filter_add_card_filter_not
        (s := rayNbrs S.coe (z ⟨2 * v.1 + 1, by omega⟩)) (p := fun w : S.verts => w.1.1 % 2 = 1)
      rw [hev_2v, Finset.card_pair hRS_ne_RM] at hsp0
      rw [hev_2v1, Finset.card_pair hRL_ne_W] at hsp1
      have ho0 := hodd_ray_card ⟨2 * v.1, by omega⟩
      have ho1 := hodd_ray_card ⟨2 * v.1 + 1, by omega⟩
      dsimp only at ho0 ho1; simp only [degl_def] at ho0 ho1 ⊢; omega
    · rintro ⟨h20, h21⟩
      -- Orientation 1: `z (2v)` has THREE distinct even ray neighbours: `RS.getVert 1`,
      -- `RM.getVert 1`, and `W.getVert (a - 1)`!
      have hWrev_ray : IsRay S.coe a (W.reverse.copy h20 rfl) :=
        hcp_r h20 W.reverse ⟨⟨hWp.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hWlen, ha,
          by have := h20 ▸ (hz_sp ⟨2 * v.1, by omega⟩).2.2.1; omega,
          by have := hxB_deg1 ⟨2 * v.1 + 1, by omega⟩ h21; omega,
          fun d h0 hL => by
            rw [SimpleGraph.Walk.getVert_reverse W d]
            exact hWdeg2 (W.length - d) (by omega) (by omega)⟩,
          h20 ▸ (hz_sp _).2.2.1, hxB_deg1 ⟨2 * v.1 + 1, by omega⟩ h21⟩
      have hW_end : W.getVert a = z ⟨2 * v.1, by omega⟩ := by
        simpa [hWlen, h20] using W.getVert_length
      have hadjB : S.coe.Adj (z ⟨2 * v.1, by omega⟩) (W.getVert (a - 1)) := by
        have := (W.adj_getVert_succ (i := a - 1) (by omega)).symm
        rwa [show a - 1 + 1 = a by omega, hW_end] at this
      have hWprev_ray : W.getVert (a - 1) ∈ (rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)).filter
          (fun w => ¬w.1.1 % 2 = 1) := by
        rw [Finset.mem_filter, mem_rayNbrs_iff_local]
        refine ⟨⟨hadjB, a, hadjB, xB ⟨2 * v.1 + 1, by omega⟩, W.reverse.copy h20 rfl, hWrev_ray,
          ?_⟩, by have := (hWcol (a - 1) (by omega)).1; omega⟩
        rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse W 1, hWlen]
      have hWprev_col : col (W.getVert (a - 1)) = (if a = 1 then forkV2 v.1
          else forkBInt k a b v.1 (a - 1)) := by
        have := (hWcol (a - 1) (by omega)).2
        by_cases ha1 : a = 1
        · simp only [ha1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
        · simp only [ha1, show a - 1 ≠ 0 by omega, show a - 1 < a by omega, ↓reduceIte] at this ⊢
          exact this
      have hW_ne_RS : W.getVert (a - 1) ≠ RS.getVert 1 := fun h => by
        have hc := congrArg col h; rw [hWprev_col, hRS1_col] at hc
        have hV2 := forkV2_lt v.2
        split_ifs at hc with h1
        · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v.1); omega
        · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1) (by omega : a - 1 < a)).1
          have := (forkSInt_bounds v.2 le_rfl (by omega : 1 < a)).2; omega
      have hW_ne_RM : W.getVert (a - 1) ≠ RM.getVert 1 := fun h => by
        have hc := congrArg col h; rw [hWprev_col, hRM1_col] at hc
        have hV2 := forkV2_lt v.2
        split_ifs at hc with h1 h2 h2
        · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v.1); omega
        · have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).1; omega
        · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1) (by omega : a - 1 < a)).2
          have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v.1); omega
        · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1) (by omega : a - 1 < a)).1
          have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).2; omega
      have hev_2v : ((rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)).filter (fun w => ¬w.1.1 % 2 = 1)) =
          {W.getVert (a - 1), RS.getVert 1, RM.getVert 1} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw_mem
          have hwf := Finset.mem_filter.mp hw_mem
          have hadj := (mem_rayNbrs_iff_local.mp hwf.1).1
          rcases fork_even_adj_char hw hspec hcross_src hx hpat (hz_sp _).1 hadj with
            ⟨hw_ev, hq1, hq2, hqadj⟩ | ⟨hwo, _⟩
          · have hqadj' : Q.toSimpleGraph.Adj (forkV1 v.1) (col w) := by
              change Q.toSimpleGraph.Adj (col (z ⟨2 * v.1, by omega⟩)) (col w) at hqadj
              rwa [hcol_z2v] at hqadj
            obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain hq1 hq2 hqadj
            rcases forkQ_adj_forkV1 ha hb v.2 hqadj' with hqS | hqM | hqB
            · right; left
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1, by omega⟩, RS.getVert 1)
                ⟨(hz_sp _).1, (hRScol 1 ha).1, rfl, hRS1_col.trans hqS.symm, by
                  have := RS.adj_getVert_succ (i := 0) (by have := hRS.1.2.1; omega)
                  rwa [RS.getVert_zero] at this⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
            · right; right
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1, by omega⟩, RM.getVert 1)
                ⟨(hz_sp _).1, (hRMcol 1 hb).1, rfl, hRM1_col.trans hqM.symm, by
                  have := RM.adj_getVert_succ (i := 0) (by have := hRM.1.2.1; omega)
                  rwa [RM.getVert_zero] at this⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
            · left
              have h1 := huniq (z ⟨2 * v.1, by omega⟩, w) ⟨(hz_sp _).1, hw_ev, rfl, rfl, hadj⟩
              have h2 := huniq (z ⟨2 * v.1, by omega⟩, W.getVert (a - 1))
                ⟨(hz_sp _).1, (hWcol (a - 1) (by omega)).1, rfl, hWprev_col.trans hqB.symm, hadjB⟩
              exact congrArg Prod.snd (h1.trans h2.symm)
          · exact absurd hwo hwf.2
        · rintro (rfl | rfl | rfl); exacts [hWprev_ray, hRS1_ray, hRM1_ray]
      have hcard3 :
          ({W.getVert (a - 1), RS.getVert 1, RM.getVert 1} : Finset S.verts).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hW_ne_RS, hW_ne_RM]), Finset.card_pair hRS_ne_RM]
      have hsp0 := Finset.card_filter_add_card_filter_not
        (s := rayNbrs S.coe (z ⟨2 * v.1, by omega⟩)) (p := fun w : S.verts => w.1.1 % 2 = 1)
      rw [hev_2v, hcard3] at hsp0
      have ho0 := hodd_ray_card ⟨2 * v.1, by omega⟩
      dsimp only at ho0; simp only [degl_def] at ho0 ⊢; omega
  -- **Claim 7 (Threshold-`M` counting)**: EVERY `v : Fin N` has Orientation 0!
  have horient0 : ∀ v : Fin N,
      xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
      xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩ := by
    let Bad : Finset (Fin N) := Finset.univ.filter fun v =>
      xB ⟨2 * v.1, by omega⟩ = z ⟨2 * v.1, by omega⟩
    by_cases hBad : Bad.Nonempty
    · exfalso
      let v₀ := Bad.min' hBad
      have hv₀_mem := Finset.mem_filter.mp (Finset.min'_mem Bad hBad)
      have hv₀_o1 : xB ⟨2 * v₀.1, by omega⟩ = z ⟨2 * v₀.1, by omega⟩ ∧
          xB ⟨2 * v₀.1 + 1, by omega⟩ ≠ z ⟨2 * v₀.1 + 1, by omega⟩ :=
        (horient_dichot v₀).resolve_left (fun h => h.2 hv₀_mem.2)
      let M := degl T.induced ⟨sources.getD (2 * v₀.1) 0, forkSource_mem_T hw (by omega)⟩ + 1
      let A_T : Finset (Fin (2 * N)) := Finset.univ.filter fun idx =>
        M ≤ degl T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩
      let A_S : Finset (Fin (2 * N)) := Finset.univ.filter fun idx =>
        M ≤ degl S.coe (z idx)
      have hAT_sub : A_T ⊆ A_S := by
        intro idx hidx
        have hM := (Finset.mem_filter.mp hidx).2
        have hlt : idx.1 < 2 * v₀.1 := by
          by_contra hge
          by_cases heq : idx.1 = 2 * v₀.1
          · simp only [heq, M] at hM; omega
          · have hpw := List.pairwise_iff_getElem.mp hw.hsrc_sorted (2 * v₀.1) idx.1
              (by rw [hw.hsrc_len]; omega) (by rw [hw.hsrc_len]; exact idx.2) (by omega)
            rw [deglBool_eq_degl hT (hw.hsrc_mem _ (List.getElem_mem _)),
              deglBool_eq_degl hT (hw.hsrc_mem _ (List.getElem_mem _))] at hpw
            have h1 : sources[idx.1]'(by rw [hw.hsrc_len]; exact idx.2) = sources.getD idx.1 0 :=
              (List.getD_eq_getElem sources 0 _).symm
            have h2 : sources[2 * v₀.1]'(by rw [hw.hsrc_len]; omega) = sources.getD (2 * v₀.1) 0 :=
              (List.getD_eq_getElem sources 0 _).symm
            have hpw' : degl T.induced ⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ ≤
                degl T.induced ⟨sources.getD (2 * v₀.1) 0, forkSource_mem_T hw (by omega)⟩ := by
              convert hpw using 2
              · exact Subtype.ext h1.symm
              · exact Subtype.ext h2.symm
            dsimp only [M] at hM; omega
        let v : Fin N := ⟨idx.1 / 2, by omega⟩
        have hv_notBad : v ∉ Bad := fun hm => by
          have := Finset.min'_le Bad v hm
          have : v₀.1 ≤ v.1 := this
          dsimp only [v] at this; omega
        have hv_o0 : xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
            xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩ :=
          (horient_dichot v).resolve_right (fun h => hv_notBad
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩))
        have hdegl_eq := (hdegl_even_eq v).1 hv_o0
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hev : idx.1 % 2 = 0
        · have hi : idx = ⟨2 * v.1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
          have hiv : idx.1 = 2 * v.1 := congrArg Fin.val hi
          rw [hi, hdegl_eq.1]
          convert hM using 2
          exact Subtype.ext (congrArg (fun n => sources.getD n 0) hiv.symm)
        · have hi : idx = ⟨2 * v.1 + 1, by omega⟩ := Fin.ext (by dsimp only [v]; omega)
          have hiv : idx.1 = 2 * v.1 + 1 := congrArg Fin.val hi
          rw [hi, hdegl_eq.2]
          convert hM using 2
          exact Subtype.ext (congrArg (fun n => sources.getD n 0) hiv.symm)
      have hstrict : A_T.card < A_S.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hAT_sub, fun heq => by
          have hin : (⟨2 * v₀.1, by omega⟩ : Fin (2 * N)) ∈ A_S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [(hdegl_even_eq v₀).2 hv₀_o1]⟩
          rw [← heq, Finset.mem_filter] at hin
          dsimp only [M] at hin; omega⟩)
      -- Total sources with `M ≤ degl` are equal in `S` and `T` via `eIso`!
      have hiso_degl : ∀ u : S.verts, degl S.coe u = degl T.induced (eIso u) := fun u => by
        simp only [degl_def]
        refine Finset.card_bij (fun w _ => eIso w) (fun w hw => ?_)
          (fun _ _ _ _ h => eIso.injective h) (fun wT hwT => ?_)
        · rw [mem_rayNbrs_iff_local] at hw ⊢
          refine ⟨eIso.map_rel_iff.mpr hw.1, ?_⟩
          rcases hw.2 with ⟨m, _, ℓ, R, hR, hR1⟩
          refine ⟨m, eIso.map_rel_iff.mpr hw.1, eIso ℓ, R.map eIso.toHom, ?_,
            by simp [SimpleGraph.Walk.getVert_map, hR1]⟩
          have hlen := SimpleGraph.Walk.length_map eIso.toHom R
          have hds : T.induced.degree (eIso u) = S.coe.degree u := eIso.degree_eq u
          have hdℓ : T.induced.degree (eIso ℓ) = S.coe.degree ℓ := eIso.degree_eq ℓ
          have hs3 : 3 ≤ S.coe.degree u := hR.2.1
          refine ⟨⟨hR.1.1.map eIso.injective, by rw [hlen]; exact hR.1.2.1, hR.1.2.2.1,
            by omega, by have := hR.2.2; omega, fun i hi0 hiL => by
              rw [SimpleGraph.Walk.getVert_map]
              change T.induced.degree (eIso (R.getVert i)) = 2
              rw [eIso.degree_eq]
              exact hR.1.2.2.2.2.2 i hi0 hiL⟩,
            by simp only [IsSource_def]; omega, by have := hR.2.2; omega⟩
        · refine ⟨eIso.symm wT, ?_, eIso.apply_symm_apply wT⟩
          rw [mem_rayNbrs_iff_local] at hwT ⊢
          have hadjS : S.coe.Adj u (eIso.symm wT) := by
            rw [← eIso.map_rel_iff, eIso.apply_symm_apply]; exact hwT.1
          refine ⟨hadjS, ?_⟩
          rcases hwT.2 with ⟨m, _, ℓT, p, hp, hp1⟩
          refine ⟨m, hadjS, eIso.symm ℓT,
            (p.map eIso.symm.toHom).copy (eIso.symm_apply_apply u) rfl,
            ?_, by simp [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map, hp1]⟩
          have hcp : ∀ {a₁ a₂ b₁ : S.verts} (he : a₁ = a₂) (P : S.coe.Walk a₁ b₁),
              IsRay S.coe m P → IsRay S.coe m (P.copy he rfl) := by rintro _ _ _ rfl P hP; exact hP
          have hlen := SimpleGraph.Walk.length_map eIso.symm.toHom p
          have hds : S.coe.degree (eIso.symm (eIso u)) = T.induced.degree (eIso u) :=
            eIso.symm.degree_eq (eIso u)
          have hdℓ : S.coe.degree (eIso.symm ℓT) = T.induced.degree ℓT := eIso.symm.degree_eq ℓT
          have hs3 : 3 ≤ T.induced.degree (eIso u) := hp.2.1
          exact hcp _ _ ⟨⟨hp.1.1.map eIso.symm.injective, by rw [hlen]; exact hp.1.2.1, hp.1.2.2.1,
            by change S.coe.degree (eIso.symm (eIso u)) ≠ 2; omega,
            by have := hp.2.2; omega, fun i hi0 hiL => by
              rw [SimpleGraph.Walk.getVert_map]
              change S.coe.degree (eIso.symm (p.getVert i)) = 2
              rw [eIso.symm.degree_eq]
              exact hp.1.2.2.2.2.2 i hi0 hiL⟩,
            by change 3 ≤ S.coe.degree (eIso.symm (eIso u)); omega,
            by have := hp.2.2; omega⟩
      let S_big := (Finset.univ : Finset S.verts).filter fun u =>
        3 ≤ S.coe.degree u ∧ M ≤ degl S.coe u
      let T_big := (Finset.univ : Finset {v // v ∈ T.vertices}).filter fun u =>
        3 ≤ T.induced.degree u ∧ M ≤ degl T.induced u
      have hST_eq : S_big.card = T_big.card :=
        Finset.card_bij (fun u _ => eIso u)
          (fun u hu => by
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, by rw [eIso.degree_eq]; exact hu.2.1,
              by rw [← hiso_degl]; exact hu.2.2⟩)
          (fun _ _ _ _ h => eIso.injective h)
          (fun v hv => ⟨eIso.symm v, by
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨Finset.mem_univ _, by
              have hd := eIso.degree_eq (eIso.symm v); rw [eIso.apply_symm_apply] at hd
              rw [← hd]; exact hv.2.1,
              by rw [hiso_degl, eIso.apply_symm_apply]; exact hv.2.2⟩,
            eIso.apply_symm_apply v⟩)
      have hS_sp := Finset.card_filter_add_card_filter_not (s := S_big)
        (p := fun u : S.verts => u.1.1 % 2 = 0)
      have hT_sp := Finset.card_filter_add_card_filter_not (s := T_big)
        (p := fun u : {v // v ∈ T.vertices} => u.1 ∈ C)
      have hS_ev_eq : (S_big.filter (fun u => u.1.1 % 2 = 0)).card = A_S.card := by
        refine (Finset.card_bij (fun idx _ => z idx) (fun idx hidx => ?_)
          (fun _ _ _ _ h => hz_inj h) (fun u hu => ?_)).symm
        · rw [Finset.mem_filter] at hidx ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_sp idx).2.2.1, hidx.2⟩,
            (hz_sp idx).1⟩
        · rw [Finset.mem_filter, Finset.mem_filter] at hu
          obtain ⟨idx, rfl⟩ := (heven_src u hu.2).mp hu.1.2.1
          exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1.2.2⟩, rfl⟩
      have hT_c_eq : (T_big.filter (fun u => u.1 ∈ C)).card = A_T.card := by
        refine (Finset.card_bij
          (fun idx _ => (⟨sources.getD idx.1 0, forkSource_mem_T hw idx.2⟩ : {v // v ∈ T.vertices}))
          (fun idx hidx => ?_) (fun i₁ _ i₂ _ heq => ?_) (fun u hu => ?_)).symm
        · rw [Finset.mem_filter] at hidx ⊢
          have hm : sources.getD idx.1 0 ∈ sources := by
            rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact idx.2)]
            exact List.getElem_mem _
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw.hsrc_fork _ hm).2.2.1, hidx.2⟩,
            forkSource_mem_C hw idx.2⟩
        · have hv := congrArg Subtype.val heq
          dsimp only at hv
          rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact i₁.2),
            List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact i₂.2)] at hv
          exact Fin.ext (hw.hsrc_nodup.getElem_inj_iff.mp hv)
        · rw [Finset.mem_filter, Finset.mem_filter] at hu
          have hms := (forkCoreVerts_deg_ge3_iff hT hw hu.2).mp hu.1.2.1
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hms
          have hidx' : idx < 2 * N := by rw [← hw.hsrc_len]; exact hidx
          have hue :
              (⟨sources.getD idx 0, forkSource_mem_T hw hidx'⟩ : {v // v ∈ T.vertices}) = u :=
            Subtype.ext (by dsimp only; rw [List.getD_eq_getElem sources 0 hidx]; exact hget)
          exact ⟨⟨idx, hidx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue.symm ▸ hu.1.2.2⟩, hue⟩
      have hodd_nc_eq : (S_big.filter (fun u => ¬u.1.1 % 2 = 0)).card =
          (T_big.filter (fun u => u.1 ∉ C)).card := by
        refine Finset.card_bij
          (fun u hu => (hodd_is_emb u (by
            have := (Finset.mem_filter.mp hu).2; omega)).choose)
          (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun s₀ hs₀ => ?_)
        · rw [Finset.mem_filter, Finset.mem_filter] at hu ⊢
          have huo : u.1.1 % 2 = 1 := by omega
          obtain ⟨hwn, hu_eq⟩ := (hodd_is_emb u huo).choose_spec
          have hdeg : 3 ≤ T.induced.degree (hodd_is_emb u huo).choose := by
            rw [← hdeg_odd _ hwn, ← hu_eq]; exact hu.1.2.1
          exact ⟨⟨Finset.mem_univ _, hdeg, by
            rw [← hdegl_odd_eq _ hwn hdeg, ← hu_eq]; exact hu.1.2.2⟩, hwn⟩
        · have h1 := (hodd_is_emb u₁ (by have := (Finset.mem_filter.mp hu₁).2; omega)).choose_spec.2
          have h2 := (hodd_is_emb u₂ (by have := (Finset.mem_filter.mp hu₂).2; omega)).choose_spec.2
          exact h1.trans ((congrArg embOdd (Subtype.ext heq)).trans h2.symm)
        · rw [Finset.mem_filter, Finset.mem_filter] at hs₀
          refine ⟨embOdd ⟨s₀, hs₀.2⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdeg_odd]; exact hs₀.1.2.1,
              by rw [hdegl_odd_eq _ hs₀.2 hs₀.1.2.1]; exact hs₀.1.2.2⟩,
              by dsimp only [embOdd]; omega⟩, ?_⟩
          have h2 :=
            (hodd_is_emb (embOdd ⟨s₀, hs₀.2⟩) (by dsimp only [embOdd]; omega)).choose_spec.2
          exact congrArg Subtype.val (hembOdd_inj h2.symm)
      omega
    · intro v
      exact (horient_dichot v).resolve_right (fun h => hBad ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩)
  exact ⟨z, xB, leafS, leafM, leafL, hz_sp, heven_src, hxB_sub, hS_inj, hM_inj, hL_inj,
    hR_all, huniv_nonCore, hB_unbroken, hxB_deg1, horient0⟩

/-- **Claim 7 (Orientation 0)**: For every valid (`¬ForkInvalid`) rainbow `T`-copy `S`,
every bridge `E_v^a` (`v < N`) attaches to `z (2v + 1)` and ends at a degree-1 leaf `xB (2v)`. -/
theorem fork_valid_orientation_zero {T : Graph} (hT : T.induced.IsTree)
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
          (∀ d, 0 < d → d < a → S.coe.degree (W.getVert d) = 2)) ∧
      (∀ idx : Fin (2 * N), xB idx ≠ z idx → S.coe.degree (xB idx) = 1) ∧
      (∀ v : Fin N,
        xB ⟨2 * v.1 + 1, by omega⟩ = z ⟨2 * v.1 + 1, by omega⟩ ∧
        xB ⟨2 * v.1, by omega⟩ ≠ z ⟨2 * v.1, by omega⟩) :=
  @fork_valid_orientation_zero_aux T hT k a b sources raysA raysB hw hspec hcross_src x hx hpat S
    _ _ hIso hRain (fork_valid_orient_dichot hT hw hspec hcross_src hx hpat hIso hRain hValid)

end ForkOrient

end Papers.arxiv_2301_01696
