module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Algorithm.Invariants
public import Papers.arxiv_2310_00350.Persistence

/-!
# Persistence Diagram Correctness via the Active-Component Snapshot Invariant

This module proves that the repaired Section 4 one-pass union-find algorithm (`main.tex` lines
156–265) of Bobrowski–Skraba, *Cluster-Persistence for Weighted Graphs* (`arXiv:2310.00350v1`),
outputs the exact $k$-cluster persistence diagram `kClusterDiagram G W k`:

- For arbitrary edge weights `W` and `2 ≤ k` (or `k = 1` with `initZero`), filtering off-diagonal
  pairs `(b, d)` with `b < d` from `final.dgm` reproduces `kClusterDiagram G W k` identically.
- Under the standing Section 4 assumption that `W` is injective on `G.edgeSet` (`main.tex:161`),
  every emitted pair satisfies `b < d` automatically, so `final.dgm = kClusterDiagram G W k`.

## Main declarations

- `Papers.arxiv_2310_00350.activeCount`: count of active component roots born at or before `r`.
- `Papers.arxiv_2310_00350.onePassRun_dgm_filter_eq_kClusterDiagram`: diagram correctness for
  arbitrary edge weights and `2 ≤ k`.
- `Papers.arxiv_2310_00350.onePassRun_dgm_eq_kClusterDiagram_of_injOn`: exact unfiltered
  diagram correctness under injective edge weights and `2 ≤ k`.
- `Papers.arxiv_2310_00350.onePassRunZeroInit_one_dgm_filter_eq_kClusterDiagram`: diagram
  correctness for `k = 1` with `τ ≡ 0` initialization (`main.tex:187–188`).

## Source correspondence

- `main.tex` Section 4 (`sec:alg`, lines 161, 187–188, 251–258).

## Formalization Notes

- Uses the repaired condition `SIZE(u) + SIZE(v) ≥ k` (fixing literal `> k` at `main.tex:223`);
  see `Papers.arxiv_2310_00350.Algorithm.Counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u

section DiagramCorrectness

variable {V : Type u}

/-- Number of active component roots in state `s` born at or before time `r`. -/
noncomputable def activeCount [Fintype V] [DecidableEq V] (s : OnePassState V) (r : ℝ≥0) : ℕ :=
  (Finset.univ.filter fun x : V ↦ s.root x = x ∧ s.tau x ≤ (r : WithTop ℝ≥0)).card

private lemma activeCount_eq_ncard [Fintype V] [LinearOrder V] {W : Sym2 V → ℝ≥0} {k : ℕ}
    {pref : List (V × V)} {s : OnePassState V} (hinv : OnePassInv W k pref s) (r : ℝ≥0) :
    activeCount s r =
      ({C : (edgeListGraph pref).ConnectedComponent |
        ∃ v : V, (edgeListGraph pref).connectedComponentMk v = C ∧
          kClusterVertexTime (edgeListGraph pref) W k v ≤ (r : WithTop ℝ≥0)}).ncard := by
  classical
  let H := edgeListGraph pref
  let S : Finset V := Finset.univ.filter fun x : V ↦ s.root x = x ∧ s.tau x ≤ (r : WithTop ℝ≥0)
  let φ : S → H.ConnectedComponent := fun x ↦ H.connectedComponentMk x.1
  have hinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    have hreach : s.mst.Reachable a.1 b.1 :=
      (hinv.mstInv.reachable_iff a.1 b.1).mpr (ConnectedComponent.exact hab)
    have hroot : s.root a.1 = s.root b.1 := (hinv.mstInv.root_eq_iff a.1 b.1).mpr hreach
    have ha := (Finset.mem_filter.mp a.2).2.1
    have hb := (Finset.mem_filter.mp b.2).2.1
    exact ha.symm.trans (hroot.trans hb)
  have hrange : Set.range φ =
      {C : H.ConnectedComponent | ∃ v : V, H.connectedComponentMk v = C ∧
        kClusterVertexTime H W k v ≤ (r : WithTop ℝ≥0)} := by
    ext C
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have htau : s.tau x ≤ (r : WithTop ℝ≥0) := (Finset.mem_filter.mp hx).2.2
      exact ⟨x, rfl, hinv.tau_eq_kCluster x ▸ htau⟩
    · rintro ⟨v, rfl, hv⟩
      have hrv_mem : s.root v ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv.mstInv.root_idem v, ?_⟩
        have hle : s.tau (s.root v) ≤ s.tau v := by
          rw [hinv.root_canonical v]
          exact (canonicalComponentRep_spec _ _ _).2.2.1 v (s.self_mem_component v)
        exact hle.trans (hinv.tau_eq_kCluster v ▸ hv)
      refine ⟨⟨s.root v, hrv_mem⟩, ?_⟩
      apply ConnectedComponent.sound
      rw [← hinv.mstInv.reachable_iff, ← hinv.mstInv.root_eq_iff]
      exact hinv.mstInv.root_idem v
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private lemma activeCount_add_countP_step [Fintype V] [LinearOrder V] {W : Sym2 V → ℝ≥0} {k : ℕ}
    {pref : List (V × V)} {s : OnePassState V} {e : V × V} {r t : ℝ≥0}
    (hinv : OnePassInv W k pref s) (hne : e.1 ≠ e.2)
    (hmax : ∀ e₀ ∈ pref, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2))
    (hrt : r ≤ t) (htw : t < W s(e.1, e.2)) :
    activeCount (onePassStep W k s e) r +
        (onePassStep W k s e).dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) =
      activeCount s r + s.dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) := by
  classical
  let u := e.1
  let v := e.2
  let w := W s(u, v)
  have hrw : r < w := lt_of_le_of_lt hrt htw
  by_cases hsame : s.root u = s.root v
  · have hstep : onePassStep W k s e = s := onePassStep_of_root_eq W k s e hsame
    rw [hstep]
  · let s' := onePassStep W k s e
    let Cu := s.component u
    let Cv := s.component v
    let ru := s.root u
    let rv := s.root v
    have hinv' : OnePassInv W k (pref ++ [e]) s' := onePassInv_step hinv hne hmax
    have hru_ne_rv : ru ≠ rv := hsame
    have hru_idem : s.root ru = ru := hinv.mstInv.root_idem u
    have hrv_idem : s.root rv = rv := hinv.mstInv.root_idem v
    have hru_Cu : ru ∈ Cu := by simp [Cu, ru, hru_idem]
    have hrv_Cv : rv ∈ Cv := by simp [Cv, rv, hrv_idem]
    have hdisj : Disjoint Cu Cv := by
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      rw [OnePassState.mem_component] at h1 h2
      exact hsame (h1.symm.trans h2)
    let newRoot :=
      if filtrationVertexKey s'.tau ru ≤ filtrationVertexKey s'.tau rv then ru else rv
    have hroot' : ∀ x : V, s'.root x = if x ∈ Cu ∨ x ∈ Cv then newRoot else s.root x :=
      onePassStep_root_of_root_ne W k s e hsame
    have hnew_mem : newRoot ∈ Cu ∨ newRoot ∈ Cv := by
      dsimp only [newRoot]; split_ifs
      · exact Or.inl hru_Cu
      · exact Or.inr hrv_Cv
    have htau'_def : ∀ x : V, s'.tau x =
        if k ≤ Cu.card + Cv.card then
          if (Cu.card < k ∧ x ∈ Cu) ∨ (Cv.card < k ∧ x ∈ Cv) then (w : WithTop ℝ≥0) else s.tau x
        else s.tau x := onePassStep_tau_of_root_ne W k s e hsame
    have htau_ru_iff : s'.tau ru ≤ (r : WithTop ℝ≥0) ↔ s.tau ru ≤ (r : WithTop ℝ≥0) := by
      have hnotv : ru ∉ Cv := Finset.disjoint_left.mp hdisj hru_Cu
      rw [htau'_def ru]
      split_ifs with h1 h2
      · have hlt : Cu.card < k := h2.elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hnotv)
        have htop : s.tau ru = ⊤ := (hinv.tau_eq_top_iff ru).mpr (by
          have : s.component ru = Cu := by ext a; simp [Cu, ru, hru_idem]
          rw [this]; exact hlt)
        rw [htop, WithTop.coe_le_coe]
        exact ⟨fun h ↦ absurd h (not_le_of_gt hrw),
          fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top r))⟩
      · rfl
      · rfl
    have htau_rv_iff : s'.tau rv ≤ (r : WithTop ℝ≥0) ↔ s.tau rv ≤ (r : WithTop ℝ≥0) := by
      have hnotu : rv ∉ Cu := Finset.disjoint_right.mp hdisj hrv_Cv
      rw [htau'_def rv]
      split_ifs with h1 h2
      · have hlt : Cv.card < k := h2.elim (fun h ↦ absurd h.2 hnotu) (fun h ↦ h.1)
        have htop : s.tau rv = ⊤ := (hinv.tau_eq_top_iff rv).mpr (by
          have : s.component rv = Cv := by ext a; simp [Cv, rv, hrv_idem]
          rw [this]; exact hlt)
        rw [htop, WithTop.coe_le_coe]
        exact ⟨fun h ↦ absurd h (not_le_of_gt hrw),
          fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top r))⟩
      · rfl
      · rfl
    have htau_new_iff :
        s'.tau newRoot ≤ (r : WithTop ℝ≥0) ↔
          s.tau ru ≤ (r : WithTop ℝ≥0) ∨ s.tau rv ≤ (r : WithTop ℝ≥0) := by
      rw [← htau_ru_iff, ← htau_rv_iff]
      dsimp only [newRoot]
      split_ifs with hcmp
      · have hle : s'.tau ru ≤ s'.tau rv := by
          rcases (filtrationVertexKey_le_iff s'.tau ru rv).mp hcmp with hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        exact ⟨Or.inl, fun h ↦ h.elim id (hle.trans)⟩
      · have hle : s'.tau rv ≤ s'.tau ru := by
          rcases (filtrationVertexKey_le_iff s'.tau rv ru).mp (le_of_not_ge hcmp) with
            hlt | ⟨heq, _⟩
          · exact hlt.le
          · exact heq.le
        exact ⟨Or.inr, fun h ↦ h.elim (hle.trans) id⟩
    -- Decompose `activeCount s r` and `activeCount s' r` outside vs inside `Cu ∪ Cv`.
    let Out : Finset V := Finset.univ.filter fun x : V ↦
      ¬ (x ∈ Cu ∨ x ∈ Cv) ∧ s.root x = x ∧ s.tau x ≤ (r : WithTop ℝ≥0)
    let InS : Finset V := Finset.univ.filter fun x : V ↦
      (x ∈ Cu ∨ x ∈ Cv) ∧ s.root x = x ∧ s.tau x ≤ (r : WithTop ℝ≥0)
    let InS' : Finset V := Finset.univ.filter fun x : V ↦
      (x ∈ Cu ∨ x ∈ Cv) ∧ s'.root x = x ∧ s'.tau x ≤ (r : WithTop ℝ≥0)
    have hact_s : activeCount s r = Out.card + InS.card := by
      unfold activeCount
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Out, InS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; tauto
      · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hact_s' : activeCount s' r = Out.card + InS'.card := by
      unfold activeCount
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [Out, InS', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ Cu ∨ x ∈ Cv
        · simp [hx]
        · have hr_eq : s'.root x = s.root x := by rw [hroot' x]; simp only [hx, ↓reduceIte]
          have ht_eq : s'.tau x = s.tau x := by
            push Not at hx; rw [htau'_def x]; simp [hx.1, hx.2]
          simp [hx, hr_eq, ht_eq]
      · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hInS_card : InS.card =
        (if s.tau ru ≤ (r : WithTop ℝ≥0) then 1 else 0) +
        (if s.tau rv ≤ (r : WithTop ℝ≥0) then 1 else 0) := by
      have hset : InS =
          (if s.tau ru ≤ (r : WithTop ℝ≥0) then {ru} else ∅) ∪
          (if s.tau rv ≤ (r : WithTop ℝ≥0) then {rv} else ∅) := by
        ext x
        simp only [InS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hxu | hxv, hfix, hle⟩
          · rw [OnePassState.mem_component, hfix] at hxu
            left; subst hxu
            split_ifs with h
            · exact Finset.mem_singleton_self _
            · exact absurd hle h
          · rw [OnePassState.mem_component, hfix] at hxv
            right; subst hxv
            split_ifs with h
            · exact Finset.mem_singleton_self _
            · exact absurd hle h
        · rintro (h1 | h2)
          · split_ifs at h1 with hle
            · rw [Finset.mem_singleton.mp h1]; exact ⟨Or.inl hru_Cu, hru_idem, hle⟩
            · exact absurd h1 (Finset.notMem_empty _)
          · split_ifs at h2 with hle
            · rw [Finset.mem_singleton.mp h2]; exact ⟨Or.inr hrv_Cv, hrv_idem, hle⟩
            · exact absurd h2 (Finset.notMem_empty _)
      have hdisj_r : Disjoint
          (if s.tau ru ≤ (r : WithTop ℝ≥0) then ({ru} : Finset V) else ∅)
          (if s.tau rv ≤ (r : WithTop ℝ≥0) then ({rv} : Finset V) else ∅) := by
        split_ifs <;> simp [hru_ne_rv]
      rw [hset, Finset.card_union_of_disjoint hdisj_r]
      split_ifs <;> simp
    have hInS'_card : InS'.card =
        if s.tau ru ≤ (r : WithTop ℝ≥0) ∨ s.tau rv ≤ (r : WithTop ℝ≥0) then 1 else 0 := by
      have hset : InS' =
          if s'.tau newRoot ≤ (r : WithTop ℝ≥0) then {newRoot} else ∅ := by
        ext x
        simp only [InS', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hfix, hle⟩
          rw [hroot' x] at hfix
          simp only [hx, ↓reduceIte] at hfix
          subst hfix
          split_ifs
          exact Finset.mem_singleton_self _
        · intro hx
          split_ifs at hx with hle
          · rw [Finset.mem_singleton.mp hx]
            exact ⟨hnew_mem, by rw [hroot' newRoot]; simp only [hnew_mem, ↓reduceIte], hle⟩
          · exact absurd hx (Finset.notMem_empty _)
      rw [hset]
      simp only [htau_new_iff]
      split_ifs <;> simp
    -- Compute the change in `dgm.countP`.
    have hdgm_count :
        s'.dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) =
          s.dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) +
            if s.tau ru ≤ (r : WithTop ℝ≥0) ∧ s.tau rv ≤ (r : WithTop ℝ≥0) then 1 else 0 := by
      have hdgm' : s'.dgm =
          if k ≤ Cu.card + Cv.card ∧ k ≤ Cu.card ∧ k ≤ Cv.card then
            (max ((s.tau ru).untopD 0) ((s.tau rv).untopD 0), w) ::ₘ s.dgm
          else s.dgm := onePassStep_dgm_of_root_ne W k s e hsame
      rw [hdgm']
      by_cases hboth : s.tau ru ≤ (r : WithTop ℝ≥0) ∧ s.tau rv ≤ (r : WithTop ℝ≥0)
      · have hne_u : s.tau ru ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hboth.1
        have hne_v : s.tau rv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hboth.2
        have hku : k ≤ Cu.card := by
          have := mt (hinv.tau_eq_top_iff ru).mpr hne_u
          have hcz : s.component ru = Cu := by ext a; simp [Cu, ru, hru_idem]
          rw [hcz] at this; omega
        have hkv : k ≤ Cv.card := by
          have := mt (hinv.tau_eq_top_iff rv).mpr hne_v
          have hcz : s.component rv = Cv := by ext a; simp [Cv, rv, hrv_idem]
          rw [hcz] at this; omega
        have hcond : k ≤ Cu.card + Cv.card ∧ k ≤ Cu.card ∧ k ≤ Cv.card := ⟨by omega, hku, hkv⟩
        have hbu : (s.tau ru).untopD 0 ≤ r := by
          cases htu : s.tau ru with
          | top => exact absurd htu hne_u
          | coe a => rw [htu] at hboth; exact WithTop.coe_le_coe.mp hboth.1
        have hbv : (s.tau rv).untopD 0 ≤ r := by
          cases htv : s.tau rv with
          | top => exact absurd htv hne_v
          | coe b => rw [htv] at hboth; exact WithTop.coe_le_coe.mp hboth.2
        simp only [hcond, hboth, and_self, ↓reduceIte]
        rw [Multiset.countP_cons_of_pos (p := fun p : ℝ≥0 × ℝ≥0 ↦ p.1 ≤ r ∧ t < p.2) _
          ⟨max_le hbu hbv, htw⟩]
      · simp only [hboth, ↓reduceIte, add_zero]
        split_ifs with hcond
        · have hne_u : s.tau ru ≠ ⊤ := by
            rw [ne_eq, hinv.tau_eq_top_iff]
            have : s.component ru = Cu := by ext a; simp [Cu, ru, hru_idem]
            rw [this]; omega
          have hne_v : s.tau rv ≠ ⊤ := by
            rw [ne_eq, hinv.tau_eq_top_iff]
            have : s.component rv = Cv := by ext a; simp [Cv, rv, hrv_idem]
            rw [this]; omega
          have hneg : ¬ (max ((s.tau ru).untopD 0) ((s.tau rv).untopD 0) ≤ r ∧ t < w) := by
            intro h
            apply hboth
            constructor
            · cases htu : s.tau ru with
              | top => exact absurd htu hne_u
              | coe a =>
                rw [htu, WithTop.untopD_coe] at h
                exact WithTop.coe_le_coe.mpr (le_trans (le_max_left a _) h.1)
            · cases htv : s.tau rv with
              | top => exact absurd htv hne_v
              | coe b =>
                rw [htv, WithTop.untopD_coe] at h
                exact WithTop.coe_le_coe.mpr (le_trans (le_max_right _ b) h.1)
          rw [Multiset.countP_cons_of_neg (p := fun p : ℝ≥0 × ℝ≥0 ↦ p.1 ≤ r ∧ t < p.2) _ hneg]
        · rfl
    have hbool : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℕ),
        (a + if P ∨ Q then 1 else 0) + (b + if P ∧ Q then 1 else 0) =
          (a + ((if P then 1 else 0) + if Q then 1 else 0)) + b := by
      intro P Q _ _ a b
      by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      omega
    rw [hact_s, hact_s', hInS_card, hInS'_card, hdgm_count]
    exact hbool _ _ _ _

private lemma activeCount_add_countP_append [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0)
    (k : ℕ) (initSt : OnePassState V) (pref suf : List (V × V)) {r t : ℝ≥0}
    (hinv_pref : OnePassInv W k pref (pref.foldl (onePassStep W k) initSt))
    (hne : ∀ e ∈ pref ++ suf, e.1 ≠ e.2)
    (hsort : (pref ++ suf).Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2))
    (hrt : r ≤ t) (hsuf : ∀ e ∈ suf, t < W s(e.1, e.2)) :
    activeCount ((pref ++ suf).foldl (onePassStep W k) initSt) r +
        ((pref ++ suf).foldl (onePassStep W k) initSt).dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) =
      activeCount (pref.foldl (onePassStep W k) initSt) r +
        (pref.foldl (onePassStep W k) initSt).dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) := by
  induction suf generalizing pref with
  | nil => simp
  | cons e rest ih =>
    have hassoc : pref ++ e :: rest = (pref ++ [e]) ++ rest := by simp
    have hne_e : e.1 ≠ e.2 := hne e (by simp)
    have hpair := List.pairwise_append.mp hsort
    have hmax : ∀ e₀ ∈ pref, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2) := fun e₀ he₀ ↦
      hpair.2.2 e₀ he₀ e (by simp)
    have htw : t < W s(e.1, e.2) := hsuf e (by simp)
    have hstep := activeCount_add_countP_step hinv_pref hne_e hmax hrt htw
    have hinv_next :
        OnePassInv W k (pref ++ [e]) ((pref ++ [e]).foldl (onePassStep W k) initSt) := by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact onePassInv_step hinv_pref hne_e hmax
    have hih := ih (pref ++ [e]) hinv_next
      (by simpa only [hassoc] using hne)
      (by simpa only [hassoc] using hsort)
      (fun e' he' ↦ hsuf e' (List.mem_cons_of_mem e he'))
    rw [hassoc, hih, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hstep

private lemma multiset_countP_disj {α : Type*} (M : Multiset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hiff : ∀ x ∈ M, P x ↔ Q x ∨ R x) (hdisj : ∀ x ∈ M, ¬ (Q x ∧ R x)) :
    M.countP P = M.countP Q + M.countP R := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := hiff a (Multiset.mem_cons_self a s)
    have h2 := hdisj a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx ↦ hiff x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hdisj x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, hs]
    by_cases hQ : Q a <;> by_cases hR : R a
    · exact absurd ⟨hQ, hR⟩ h2
    · have hP : P a := h1.mpr (Or.inl hQ)
      simp [hP, hQ, hR]; omega
    · have hP : P a := h1.mpr (Or.inr hR)
      simp [hP, hQ, hR]; omega
    · have hP : ¬ P a := fun h ↦ (h1.mp h).elim hQ hR
      simp [hP, hQ, hR]

private lemma multiset_countP_eq_count {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    M.countP (fun p ↦ p = a) = M.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.countP_cons, Multiset.count_cons, ih]
    by_cases h : x = a
    · simp [h]
    · simp [h, Ne.symm h]

private lemma mem_takeWhile_imp {α : Type*} {p : α → Bool} {l : List α} {a : α}
    (h : a ∈ l.takeWhile p) : p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.takeWhile_cons] at h
    cases hx : p x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h
    · simp only [hx, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h'
      · exact hx
      · exact ih h'

/-- **Quadrant Uniqueness for Strict Above-Diagonal Multisets**: two finite multisets of points
`(b, d)` with `b < d` having identical upper-left quadrant counts `countP (p.1 ≤ r ∧ s < p.2)`
for all `r ≤ s` are equal. -/
private lemma multiset_eq_of_countP_quadrant_eq {M₁ M₂ : Multiset (ℝ≥0 × ℝ≥0)}
    (h₁ : ∀ p ∈ M₁, p.1 < p.2) (h₂ : ∀ p ∈ M₂, p.1 < p.2)
    (hq : ∀ r s : ℝ≥0, r ≤ s →
      M₁.countP (fun p ↦ p.1 ≤ r ∧ s < p.2) = M₂.countP (fun p ↦ p.1 ≤ r ∧ s < p.2)) :
    M₁ = M₂ := by
  classical
  ext ⟨b, d⟩
  by_cases hbd : b < d
  · let coords : Multiset (ℝ≥0 × ℝ≥0) → Finset ℝ≥0 := fun M ↦
      M.toFinset.image Prod.fst ∪ M.toFinset.image Prod.snd
    let S : Finset ℝ≥0 := coords M₁ ∪ coords M₂ ∪ {b, d}
    have hmem_S₁ : ∀ p ∈ M₁, p.1 ∈ S ∧ p.2 ∈ S := fun p hp ↦
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp, rfl⟩))),
       Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp, rfl⟩)))⟩
    have hmem_S₂ : ∀ p ∈ M₂, p.1 ∈ S ∧ p.2 ∈ S := fun p hp ↦
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp, rfl⟩))),
       Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp, rfl⟩)))⟩
    let Sd := S.filter (· < d)
    have hSd : Sd.Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hbd⟩⟩
    let d' := Sd.max' hSd
    have hbd' : b ≤ d' :=
      Finset.le_max' Sd b (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hbd⟩)
    have hd'_lt : d' < d := (Finset.mem_filter.mp (Finset.max'_mem Sd hSd)).2
    have hy_split : ∀ y ∈ S, (d' < y ↔ d < y ∨ y = d) ∧ ¬ (d < y ∧ y = d) := by
      intro y hy
      refine ⟨⟨fun hgt ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ lt_irrefl d (h2 ▸ h1)⟩
      · rcases lt_trichotomy y d with hlt | rfl | hgt'
        · have hle : y ≤ d' := Finset.le_max' Sd y (Finset.mem_filter.mpr ⟨hy, hlt⟩)
          exact absurd hgt (not_lt_of_ge hle)
        · exact Or.inr rfl
        · exact Or.inl hgt'
      · rintro (hgt | rfl)
        · exact hd'_lt.trans hgt
        · exact hd'_lt
    let Sb := S.filter (· < b)
    by_cases hSb : Sb.Nonempty
    · let b' := Sb.max' hSb
      have hb'_lt : b' < b := (Finset.mem_filter.mp (Finset.max'_mem Sb hSb)).2
      have hx_split : ∀ x ∈ S, (x ≤ b ↔ x ≤ b' ∨ x = b) ∧ ¬ (x ≤ b' ∧ x = b) := by
        intro x hx
        refine ⟨⟨fun hle ↦ ?_, ?_⟩, fun ⟨h1, h2⟩ ↦ not_le_of_gt hb'_lt (h2 ▸ h1)⟩
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl (Finset.le_max' Sb x (Finset.mem_filter.mpr ⟨hx, hlt⟩))
        · rintro (hle | rfl)
          · exact (hle.trans_lt hb'_lt).le
          · exact le_rfl
      have hcorner : ∀ M : Multiset (ℝ≥0 × ℝ≥0), (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S) →
          M.countP (fun p ↦ p.1 ≤ b ∧ d' < p.2) + M.countP (fun p ↦ p.1 ≤ b' ∧ d < p.2) =
            M.countP (fun p ↦ p.1 ≤ b' ∧ d' < p.2) + M.countP (fun p ↦ p.1 ≤ b ∧ d < p.2) +
              M.count (b, d) := by
        intro M hMS
        have hA := multiset_countP_disj M
          (fun p ↦ p.1 ≤ b ∧ d' < p.2)
          (fun p ↦ p.1 ≤ b' ∧ d' < p.2)
          (fun p ↦ p.1 = b ∧ d' < p.2)
          (fun p hp ↦ by
            have := (hx_split p.1 (hMS p hp).1).1; tauto)
          (fun p hp ↦ by
            have := (hx_split p.1 (hMS p hp).1).2; tauto)
        have hB := multiset_countP_disj M
          (fun p ↦ p.1 ≤ b ∧ d < p.2)
          (fun p ↦ p.1 ≤ b' ∧ d < p.2)
          (fun p ↦ p.1 = b ∧ d < p.2)
          (fun p hp ↦ by
            have := (hx_split p.1 (hMS p hp).1).1; tauto)
          (fun p hp ↦ by
            have := (hx_split p.1 (hMS p hp).1).2; tauto)
        have hC := multiset_countP_disj M
          (fun p ↦ p.1 = b ∧ d' < p.2)
          (fun p ↦ p.1 = b ∧ d < p.2)
          (fun p ↦ p = (b, d))
          (fun p hp ↦ by
            have := (hy_split p.2 (hMS p hp).2).1
            rcases p with ⟨x, y⟩; simp only [Prod.mk.injEq]; tauto)
          (fun p hp ↦ by
            have := (hy_split p.2 (hMS p hp).2).2
            rcases p with ⟨x, y⟩; simp only [Prod.mk.injEq]; tauto)
        have hcnt := multiset_countP_eq_count M (b, d)
        omega
      have hc1 := hcorner M₁ hmem_S₁
      have hc2 := hcorner M₂ hmem_S₂
      have hq1 := hq b d' hbd'
      have hq2 := hq b' d (hb'_lt.trans hbd).le
      have hq3 := hq b' d' (hb'_lt.le.trans hbd')
      have hq4 := hq b d hbd.le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSb
      have hmin_b : ∀ x ∈ S, x ≤ b ↔ x = b := fun x hx ↦
        ⟨fun hle ↦ eq_of_le_of_not_lt hle fun hlt ↦ by
          have : x ∈ Sb := Finset.mem_filter.mpr ⟨hx, hlt⟩
          rw [hSb] at this; exact Finset.notMem_empty x this,
         fun h ↦ h.le⟩
      have hpair : ∀ M : Multiset (ℝ≥0 × ℝ≥0), (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S) →
          M.countP (fun p ↦ p.1 ≤ b ∧ d' < p.2) =
            M.countP (fun p ↦ p.1 ≤ b ∧ d < p.2) + M.count (b, d) := by
        intro M hMS
        have hA := multiset_countP_disj M
          (fun p ↦ p.1 ≤ b ∧ d' < p.2)
          (fun p ↦ p.1 ≤ b ∧ d < p.2)
          (fun p ↦ p = (b, d))
          (fun p hp ↦ by
            have hx := hmin_b p.1 (hMS p hp).1
            have hy := (hy_split p.2 (hMS p hp).2).1
            rcases p with ⟨x, y⟩; simp only [Prod.mk.injEq]; tauto)
          (fun p hp ↦ by
            have hy := (hy_split p.2 (hMS p hp).2).2
            rcases p with ⟨x, y⟩; simp only [Prod.mk.injEq]; tauto)
        have hcnt := multiset_countP_eq_count M (b, d)
        omega
      have hc1 := hpair M₁ hmem_S₁
      have hc2 := hpair M₂ hmem_S₂
      have hq1 := hq b d' hbd'
      have hq2 := hq b d hbd.le
      omega
  · have hnot1 : (b, d) ∉ M₁ := fun h ↦ hbd (h₁ (b, d) h)
    have hnot2 : (b, d) ∉ M₂ := fun h ↦ hbd (h₂ (b, d) h)
    rw [Multiset.count_eq_zero_of_notMem hnot1, Multiset.count_eq_zero_of_notMem hnot2]

/-- Core snapshot identity shared by `onePassRun` (`2 ≤ k`) and `onePassRunZeroInit` (`k = 1`). -/
private lemma foldl_dgm_filter_eq_kClusterDiagram [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    (k : ℕ) (initSt : OnePassState V)
    (hinv_pref : ∀ pref : List (V × V),
      (∀ e ∈ pref, e.1 ≠ e.2) →
      (pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) →
      OnePassInv W k pref (pref.foldl (onePassStep W k) initSt)) :
    (edges.foldl (onePassStep W k) initSt).dgm.filter (fun p ↦ p.1 < p.2) =
      kClusterDiagram G W k := by
  classical
  let stEnd := edges.foldl (onePassStep W k) initSt
  have hne_all : ∀ e ∈ edges, e.1 ≠ e.2 := fun e he ↦ G.ne_of_adj (hsorted.adj he)
  have hinv_end : OnePassInv W k edges stEnd := hinv_pref edges hne_all hsorted.pairwise
  have hG : edgeListGraph edges = G := edgeListGraph_eq_of_isSortedEdgeList hsorted
  refine multiset_eq_of_countP_quadrant_eq
    (fun p hp ↦ (Multiset.mem_filter.mp hp).2)
    (fun p hp ↦ lt_of_mem_kClusterDiagram hp)
    (fun r t hrt ↦ ?_)
  -- For `r ≤ t`, filtering `p.1 < p.2` does not change `countP (p.1 ≤ r ∧ t < p.2)`.
  have hfilt_count :
      (stEnd.dgm.filter fun p ↦ p.1 < p.2).countP (fun p ↦ p.1 ≤ r ∧ t < p.2) =
        stEnd.dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) := by
    rw [Multiset.countP_filter]
    congr 1; ext p
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt (h.1.trans hrt) h.2⟩⟩
  rw [hfilt_count]
  -- Split `edges = edgesLe ++ edgesGt` at threshold `t`.
  let edgesLe := edges.takeWhile fun e ↦ decide (W s(e.1, e.2) ≤ t)
  let edgesGt := edges.dropWhile fun e ↦ decide (W s(e.1, e.2) ≤ t)
  have hsplit : edgesLe ++ edgesGt = edges := List.takeWhile_append_dropWhile
  have hle_mem : ∀ e ∈ edgesLe, W s(e.1, e.2) ≤ t := fun e he ↦
    decide_eq_true_eq.mp (mem_takeWhile_imp (p := fun e ↦ decide (W s(e.1, e.2) ≤ t))
      (l := edges) he)
  have hgt_mem : ∀ e ∈ edgesGt, t < W s(e.1, e.2) := by
    intro e he
    cases hgt : edgesGt with
    | nil => rw [hgt] at he; exact absurd he List.not_mem_nil
    | cons e₀ rest =>
      have hhead : ¬ (W s(e₀.1, e₀.2) ≤ t) := by
        have hfalse := List.head_dropWhile_not (l := edges)
          (p := fun e ↦ decide (W s(e.1, e.2) ≤ t))
        have hne_gt : edgesGt ≠ [] := by rw [hgt]; exact List.cons_ne_nil _ _
        have hhd : edgesGt.head hne_gt = e₀ := by simp [hgt]
        have hdec := hfalse hne_gt
        rw [hhd] at hdec
        simpa [decide_eq_true_eq] using hdec
      have hlt₀ : t < W s(e₀.1, e₀.2) := lt_of_not_ge hhead
      have hpair_gt : edgesGt.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2) :=
        (List.pairwise_append.mp (hsplit.symm ▸ hsorted.pairwise)).2.1
      rw [hgt] at he hpair_gt
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hlt₀
      · exact lt_of_lt_of_le hlt₀ ((List.pairwise_cons.mp hpair_gt).1 e hrest)
  have hne_le : ∀ e ∈ edgesLe, e.1 ≠ e.2 := fun e he ↦
    hne_all e (hsplit ▸ List.mem_append_left _ he)
  have hpair_le : edgesLe.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2) :=
    (List.pairwise_append.mp (hsplit.symm ▸ hsorted.pairwise)).1
  have hinv_le : OnePassInv W k edgesLe (edgesLe.foldl (onePassStep W k) initSt) :=
    hinv_pref edgesLe hne_le hpair_le
  -- `edgeListGraph edgesLe = standardSublevel G W t`.
  have hsub_t : edgeListGraph edgesLe = standardSublevel G W t := by
    ext a b
    simp only [edgeListGraph_adj, standardSublevel_adj]
    constructor
    · rintro ⟨⟨p, hp, heq⟩, _⟩
      have hp_edges : p ∈ edges := hsplit ▸ List.mem_append_left _ hp
      have hpG : G.Adj p.1 p.2 := hsorted.adj hp_edges
      have hle_p : W s(a, b) ≤ t := heq ▸ hle_mem p hp
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hpG, hle_p⟩
      · exact ⟨hpG.symm, hle_p⟩
    · rintro ⟨hab, hWab⟩
      refine ⟨?_, G.ne_of_adj hab⟩
      have hex : ∃ p ∈ edges, s(a, b) = s(p.1, p.2) := by
        rcases hsorted.mem_of_adj hab with h1 | h2
        · exact ⟨(a, b), h1, rfl⟩
        · exact ⟨(b, a), h2, Sym2.eq_swap⟩
      obtain ⟨p, hp, heq⟩ := hex
      rw [← hsplit, List.mem_append] at hp
      rcases hp with h1 | h2
      · exact ⟨p, h1, heq⟩
      · exact absurd (heq ▸ hWab) (not_le_of_gt (hgt_mem p h2))
  -- Apply the snapshot conservation law across `edgesGt`.
  have hsnap := activeCount_add_countP_append W k initSt edgesLe edgesGt hinv_le
    (hsplit.symm ▸ hne_all) (hsplit.symm ▸ hsorted.pairwise) hrt hgt_mem
  rw [hsplit] at hsnap
  -- No pair in `(edgesLe.foldl ...).dgm` has death `> t`.
  have hdgm_le_zero :
      (edgesLe.foldl (onePassStep W k) initSt).dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) = 0 := by
    rw [Multiset.countP_eq_zero]
    intro p hp hcond
    obtain ⟨_, e₀, he₀, heq⟩ := hinv_le.dgm_mem p hp
    exact not_le_of_gt hcond.2 (heq ▸ hle_mem e₀ he₀)
  -- Identify `activeCount` at `edgesLe` with `kClusterPersistentBetti G W k r t hrt`.
  have hact_le : activeCount (edgesLe.foldl (onePassStep W k) initSt) r =
      kClusterPersistentBetti G W k r t hrt := by
    rw [activeCount_eq_ncard hinv_le r, kClusterPersistentBetti_eq_ncard_activeComponents]
    have hsub_r : standardSublevel (standardSublevel G W t) W r = standardSublevel G W r := by
      ext a b
      simp only [standardSublevel_adj]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hrt⟩, h.2⟩⟩
    have hpred : ∀ v : V,
        kClusterVertexTime (edgeListGraph edgesLe) W k v ≤ (r : WithTop ℝ≥0) ↔
          k ≤ clusterSize G W r v := by
      intro v
      rw [kClusterVertexTime_le_coe_iff, hsub_t]
      have hsz : clusterSize (standardSublevel G W t) W r v = clusterSize G W r v :=
        clusterSize_congr_standardSublevel hsub_r v
      rw [hsz]
    rw [kClusterActiveComponents_def]
    exact ncard_activeComponents_congr_graph hsub_t hpred
  -- Identify `activeCount` at `edges` with `kClusterInfiniteBars G W k r`.
  have hact_end : activeCount stEnd r = kClusterInfiniteBars G W k r := by
    rw [activeCount_eq_ncard hinv_end r, kClusterInfiniteBars_def]
    exact ncard_activeComponents_congr_graph hG fun v ↦ by
      rw [hG, kClusterVertexTime_le_coe_iff]
  -- Compare with `card_kClusterDiagram_Iic_Ioi_add_infiniteBars`.
  have hbetti := card_kClusterDiagram_Iic_Ioi_add_infiniteBars G W k hrt
  change activeCount stEnd r + stEnd.dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) =
    activeCount (edgesLe.foldl (onePassStep W k) initSt) r +
      (edgesLe.foldl (onePassStep W k) initSt).dgm.countP (fun p ↦ p.1 ≤ r ∧ t < p.2) at hsnap
  rw [hdgm_le_zero, add_zero, hact_le, hact_end] at hsnap
  omega

/-- **Section 4 Persistence Diagram Correctness (Arbitrary Edge Weights)**: for `2 ≤ k` and any
finite weighted graph `(G, W)` (without requiring distinct edge weights), filtering off-diagonal
points from `(onePassRun W k edges).dgm` reproduces `kClusterDiagram G W k` identically. -/
theorem onePassRun_dgm_filter_eq_kClusterDiagram [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) :
    (onePassRun W k edges).dgm.filter (fun p ↦ p.1 < p.2) = kClusterDiagram G W k := by
  rw [onePassRun_def]
  exact foldl_dgm_filter_eq_kClusterDiagram hsorted k (OnePassState.init V)
    (fun pref hne hsort ↦ by
      rw [← onePassRun_def]
      exact onePassInv_foldl W hk pref hne hsort)

/-- Under injective edge weights on `G.edgeSet` (the standing Section 4 assumption at
`main.tex:161`) and `2 ≤ k`, every pair emitted by `onePassRun` lies strictly above the diagonal. -/
private lemma onePassRun_dgm_lt_of_injOn [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} (hinj : Set.InjOn W G.edgeSet) {k : ℕ} (hk : 2 ≤ k)
    (pref : List (V × V)) (hG : ∀ e ∈ pref, G.Adj e.1 e.2)
    (hsort : pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) :
    ∀ p ∈ (onePassRun W k pref).dgm, p.1 < p.2 := by
  rw [onePassRun_def]
  induction pref using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hGl : ∀ e₀ ∈ l, G.Adj e₀.1 e₀.2 := fun e₀ h ↦ hG e₀ (List.mem_append_left _ h)
    have hGe : G.Adj e.1 e.2 := hG e (List.mem_append_right _ (List.mem_singleton_self _))
    have hpair := List.pairwise_append.mp hsort
    have hmax : ∀ e₀ ∈ l, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2) := fun e₀ h ↦
      hpair.2.2 e₀ h e (List.mem_singleton_self _)
    have ih' := ih hGl hpair.1
    let s := l.foldl (onePassStep W k) (OnePassState.init V)
    have hinv : OnePassInv W k l s := by
      change OnePassInv W k l (l.foldl (onePassStep W k) (OnePassState.init V))
      rw [← onePassRun_def]
      exact onePassInv_foldl W hk l (fun e₀ h ↦ G.ne_of_adj (hGl e₀ h)) hpair.1
    intro p hp
    by_cases hsame : s.root e.1 = s.root e.2
    · have hstep : onePassStep W k s e = s := onePassStep_of_root_eq W k s e hsame
      rw [hstep] at hp
      exact ih' p hp
    · have hdgm' : (onePassStep W k s e).dgm =
          if k ≤ (s.component e.1).card + (s.component e.2).card ∧
              k ≤ (s.component e.1).card ∧ k ≤ (s.component e.2).card then
            (max ((s.tau (s.root e.1)).untopD 0) ((s.tau (s.root e.2)).untopD 0),
              W s(e.1, e.2)) ::ₘ s.dgm
          else s.dgm := onePassStep_dgm_of_root_ne W k s e hsame
      rw [hdgm'] at hp
      split_ifs at hp with hcond
      · rcases Multiset.mem_cons.mp hp with rfl | hp_old
        · have hlt_w : ∀ z : V, k ≤ (s.component z).card →
              (s.tau (s.root z)).untopD 0 < W s(e.1, e.2) := by
            intro z hkz
            have hne_top : s.tau (s.root z) ≠ ⊤ := by
              rw [ne_eq, hinv.tau_eq_top_iff]
              have : s.component (s.root z) = s.component z := by
                ext a; simp [hinv.mstInv.root_idem]
              rw [this]; omega
            cases htz : s.tau (s.root z) with
            | top => exact absurd htz hne_top
            | coe t =>
              simp only [WithTop.untopD_coe]
              rcases hinv.tau_mem_weights (s.root z) t htz with ⟨hk1, _⟩ | ⟨e₀, he₀, rfl⟩
              · omega
              · have hne_edge : s(e₀.1, e₀.2) ≠ s(e.1, e.2) := by
                  intro heq
                  have hadj : (edgeListGraph l).Adj e.1 e.2 :=
                    (edgeListGraph_adj l e.1 e.2).mpr ⟨⟨e₀, he₀, heq.symm⟩, G.ne_of_adj hGe⟩
                  have hr : s.mst.Reachable e.1 e.2 :=
                    (hinv.mstInv.reachable_iff e.1 e.2).mpr hadj.reachable
                  exact hsame ((hinv.mstInv.root_eq_iff e.1 e.2).mpr hr)
                have hne_w : W s(e₀.1, e₀.2) ≠ W s(e.1, e.2) := fun heq ↦
                  hne_edge (hinj (hGl e₀ he₀) hGe heq)
                exact lt_of_le_of_ne (hmax e₀ he₀) hne_w
          exact max_lt (hlt_w e.1 hcond.2.1) (hlt_w e.2 hcond.2.2)
        · exact ih' p hp_old
      · exact ih' p hp

/-- **Section 4 Persistence Diagram Correctness (Distinct Edge Weights, `main.tex:161, 251–258`)**:
when `W` is injective on `G.edgeSet` and `2 ≤ k`, `onePassRun` emits no on-diagonal pairs and
produces `kClusterDiagram G W k` directly. -/
theorem onePassRun_dgm_eq_kClusterDiagram_of_injOn [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} (hinj : Set.InjOn W G.edgeSet) {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) {k : ℕ} (hk : 2 ≤ k) :
    (onePassRun W k edges).dgm = kClusterDiagram G W k := by
  have hlt := onePassRun_dgm_lt_of_injOn hinj hk edges (fun _ he ↦ hsorted.adj he) hsorted.pairwise
  rw [← onePassRun_dgm_filter_eq_kClusterDiagram hsorted hk]
  exact (Multiset.filter_eq_self.mpr hlt).symm

/-- For `k = 1` with `τ ≡ 0` initialization (`main.tex:187–188`), filtering off-diagonal points
from `(onePassRunZeroInit W 1 edges).dgm` also recovers `kClusterDiagram G W 1`. -/
theorem onePassRunZeroInit_one_dgm_filter_eq_kClusterDiagram [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) :
    (onePassRunZeroInit W 1 edges).dgm.filter (fun p ↦ p.1 < p.2) = kClusterDiagram G W 1 := by
  rw [onePassRunZeroInit_def]
  exact foldl_dgm_filter_eq_kClusterDiagram hsorted 1 (OnePassState.initZero V)
    (fun pref hne hsort ↦ by
      rw [← onePassRunZeroInit_def]
      exact onePassInv_foldl_zeroInit W pref hne hsort)

end DiagramCorrectness

end Papers.arxiv_2310_00350
