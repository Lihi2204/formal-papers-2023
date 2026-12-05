module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.Refutations

import Mathlib.Tactic

/-!
# Case-2 Disproof of Lemma 12 (`lem:j_sum_of_coords`)

This module formalizes the infinite $(M + 13)$-cube simple-path configuration family
`counterexampleFamily M` ($M \ge 6$), disproving both the intermediate size bound
$|L| = O(c_x + c_y)$ (`main.tex:589`) and **Lemma 12** (`lem:j_sum_of_coords`,
`main.tex:577-592`) under all standing and local hypotheses of Operation (i) (`enum:pillar_j`,
`main.tex:521-535`).

## Main definitions

* `counterexampleFamily`: infinite family of $(M + 13)$-cube valid configurations ($M \ge 6$) with
  fixed root $R$ (5 cubes), fixed high component $H$ (9 cubes) containing clearing pillar
  $P = \pillar{2}{0}{1}{4}$ with all cells of $N$ absent, and tail low component
  $L_M = \{(k, 0, 0) : 2 \le k \le M\}$.

## Main results

* `disproof_low_component_size_bound`: refutation of $|L| = O(c_x + c_y)$ (`main.tex:589`).
* `disproof_lemma_j_sum_of_coords`: Case-2 disproof of Lemma 12 (`lem:j_sum_of_coords`,
  `main.tex:577-592`), showing that for every constant $K \in \mathbb{N}$ there is a valid
  unfinished configuration satisfying every standing and local hypothesis of Operation (i) for
  which every origin-preserving move sequence to $\mathrm{shove}(\C, P, (2, 1))$ takes strictly
  more than $K(\Pi_\C - \Pi_{\C'})$ and strictly more than
  $K(\widetilde{\Pi}_\C - \widetilde{\Pi}_{\C'})$ moves.
-/

namespace Papers.arxiv_2312_15096

public section

/-- The fixed 5-cube root component $R$ of `counterexampleFamily M`. -/
private def famRoot : Finset Coord :=
  {(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (2, 2, 0)}

/-- The fixed 9-cube high component $H$ of `counterexampleFamily M`. -/
private def famHigh : Finset Coord :=
  {(2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 1, 4),
   (2, 0, 4), (2, 0, 3), (2, 0, 2), (2, 0, 1)}

/-- The tail low component $L_M = \{(k, 0, 0) : 2 \le k \le M\}$ of `counterexampleFamily M`. -/
private def famTail (M : ℕ) : Finset Coord :=
  (Finset.Icc (2 : ℤ) (M : ℤ)).image fun k ↦ (k, 0, 0)

/-- The $(M + 13)$-cube simple-path configuration family (`M ≥ 6`) refuting both
$|L| = O(c_x + c_y)$ (`main.tex:589`) and Lemma 12 (`lem:j_sum_of_coords`, `main.tex:577-592`). -/
def counterexampleFamily (M : ℕ) : Finset Coord :=
  famRoot ∪ famHigh ∪ famTail M

/-- Membership in `famTail M`. -/
private theorem mem_famTail_iff {M : ℕ} {c : Coord} :
    c ∈ famTail M ↔ 2 ≤ c.1 ∧ c.1 ≤ (M : ℤ) ∧ c.2.1 = 0 ∧ c.2.2 = 0 := by
  rcases c with ⟨cx, cy, cz⟩
  simp only [famTail, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨h1, h2, rfl, rfl⟩
  · rintro ⟨h1, h2, rfl, rfl⟩; exact ⟨cx, ⟨h1, h2⟩, rfl, rfl, rfl⟩

/-- Path rank of every cube in `counterexampleFamily M`. -/
private def idxFam (c : Coord) : ℕ :=
  if c.2.1 = 0 ∧ c.2.2 = 0 ∧ 2 ≤ c.1 then 12 + c.1.toNat
  else match c with
  | (0, 0, 0) => 0
  | (0, 1, 0) => 1
  | (0, 2, 0) => 2
  | (1, 2, 0) => 3
  | (2, 2, 0) => 4
  | (2, 2, 1) => 5
  | (2, 2, 2) => 6
  | (2, 2, 3) => 7
  | (2, 2, 4) => 8
  | (2, 1, 4) => 9
  | (2, 0, 4) => 10
  | (2, 0, 3) => 11
  | (2, 0, 2) => 12
  | (2, 0, 1) => 13
  | _ => 0

/-- `idxFam` value on `famTail M`. -/
private theorem idxFam_tail {k : ℤ} (hk : 2 ≤ k) :
    idxFam (k, 0, 0) = 12 + k.toNat := by
  simp [idxFam, hk]

/-- Every cube of `famRoot ∪ famHigh` has `idxFam ≤ 13` and `x ≤ 2`. -/
private theorem famRH_bounds :
    ∀ a ∈ famRoot ∪ famHigh, idxFam a ≤ 13 ∧ 0 ≤ a.1 ∧ a.1 ≤ 2 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 := by
  decide

/-- Every grid edge inside `counterexampleFamily M` changes `idxFam` by at most `1`. -/
private theorem idxFam_step {M : ℕ} {u v : Coord}
    (hu : u ∈ counterexampleFamily M) (hv : v ∈ counterexampleFamily M) (huv : gridAdj u v) :
    idxFam u ≤ idxFam v + 1 ∧ idxFam v ≤ idxFam u + 1 := by
  rw [gridAdj_iff] at huv
  have hRH_RH : ∀ a ∈ famRoot ∪ famHigh, ∀ b ∈ famRoot ∪ famHigh,
      |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| = 1 →
      idxFam a ≤ idxFam b + 1 ∧ idxFam b ≤ idxFam a + 1 := by decide
  have hRH_adj_tail : ∀ a ∈ famRoot ∪ famHigh, ∀ b : Coord, 2 ≤ b.1 → b.2.1 = 0 → b.2.2 = 0 →
      |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| = 1 →
      a = (2, 0, 1) ∧ b.1 = 2 := by
    intro a ha b hb2 hby hbz hab
    have hba := famRH_bounds a ha
    have hax : |a.1 - b.1| = b.1 - a.1 := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
    have hay : |a.2.1 - b.2.1| = a.2.1 := by rw [hby, sub_zero, abs_of_nonneg (by omega)]
    have haz : |a.2.2 - b.2.2| = a.2.2 := by rw [hbz, sub_zero, abs_of_nonneg (by omega)]
    have hsum : b.1 - a.1 + a.2.1 + a.2.2 = 1 := by omega
    have hcheck : ∀ x ∈ famRoot ∪ famHigh, x.2.1 + x.2.2 + (2 - x.1) ≤ 1 → x = (2, 0, 1) := by
      decide
    have haeq : a = (2, 0, 1) := hcheck a ha (by omega)
    subst haeq; exact ⟨rfl, by dsimp at hsum; omega⟩
  have hRH_T : ∀ a ∈ famRoot ∪ famHigh, ∀ b ∈ famTail M,
      |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| = 1 →
      idxFam a ≤ idxFam b + 1 ∧ idxFam b ≤ idxFam a + 1 := by
    intro a ha b hb hab
    obtain ⟨hb2, _, hby, hbz⟩ := mem_famTail_iff.mp hb
    obtain ⟨rfl, hb1⟩ := hRH_adj_tail a ha b hb2 hby hbz hab
    have hbeq : b = (2, 0, 0) := Prod.ext hb1 (Prod.ext hby hbz)
    rw [hbeq]; decide
  rcases Finset.mem_union.mp hu with huRH | huT <;> rcases Finset.mem_union.mp hv with hvRH | hvT
  · exact hRH_RH u huRH v hvRH huv
  · exact hRH_T u huRH v hvT huv
  · have h := hRH_T v hvRH u huT (by
      rw [abs_sub_comm v.1, abs_sub_comm v.2.1, abs_sub_comm v.2.2]; exact huv)
    exact ⟨h.2, h.1⟩
  · obtain ⟨hu2, _, huy, huz⟩ := mem_famTail_iff.mp huT
    obtain ⟨hv2, _, hvy, hvz⟩ := mem_famTail_iff.mp hvT
    have hueq : u = (u.1, 0, 0) := Prod.ext rfl (Prod.ext huy huz)
    have hveq : v = (v.1, 0, 0) := Prod.ext rfl (Prod.ext hvy hvz)
    rw [hueq, hveq, idxFam_tail hu2, idxFam_tail hv2]
    rw [huy, hvy, huz, hvz] at huv; norm_num at huv
    have hab := abs_le.mp (le_of_eq huv)
    omega

/-- `idxFam` is injective on `counterexampleFamily M`. -/
private theorem idxFam_inj {M : ℕ} {u v : Coord}
    (hu : u ∈ counterexampleFamily M) (hv : v ∈ counterexampleFamily M)
    (heq : idxFam u = idxFam v) : u = v := by
  have hRH_inj : ∀ a ∈ famRoot ∪ famHigh, ∀ b ∈ famRoot ∪ famHigh,
      idxFam a = idxFam b → a = b := by decide
  rcases Finset.mem_union.mp hu with huRH | huT <;> rcases Finset.mem_union.mp hv with hvRH | hvT
  · exact hRH_inj u huRH v hvRH heq
  · obtain ⟨hv2, _, hvy, hvz⟩ := mem_famTail_iff.mp hvT
    have hveq : v = (v.1, 0, 0) := Prod.ext rfl (Prod.ext hvy hvz)
    rw [hveq, idxFam_tail hv2] at heq
    have := (famRH_bounds u huRH).1; omega
  · obtain ⟨hu2, _, huy, huz⟩ := mem_famTail_iff.mp huT
    have hueq : u = (u.1, 0, 0) := Prod.ext rfl (Prod.ext huy huz)
    rw [hueq, idxFam_tail hu2] at heq
    have := (famRH_bounds v hvRH).1; omega
  · obtain ⟨hu2, _, huy, huz⟩ := mem_famTail_iff.mp huT
    obtain ⟨hv2, _, hvy, hvz⟩ := mem_famTail_iff.mp hvT
    have hueq : u = (u.1, 0, 0) := Prod.ext rfl (Prod.ext huy huz)
    have hveq : v = (v.1, 0, 0) := Prod.ext rfl (Prod.ext hvy hvz)
    rw [hueq, hveq, idxFam_tail hu2, idxFam_tail hv2] at heq
    exact Prod.ext (by omega) (Prod.ext (huy.trans hvy.symm) (huz.trans hvz.symm))

/-- Upper bound on `u.1` from `idxFam u < idxFam c` inside `counterexampleFamily M`. -/
private theorem fam_x_le_of_idx_lt {M : ℕ} {u c : Coord} (hu : u ∈ counterexampleFamily M)
    (hc : c ∈ counterexampleFamily M) (hlt : idxFam u < idxFam c) :
    u.1 ≤ max 2 c.1 := by
  rcases Finset.mem_union.mp hu with huRH | huT
  · have := (famRH_bounds u huRH).2.2.1; omega
  · obtain ⟨hu2, _, huy, huz⟩ := mem_famTail_iff.mp huT
    have hueq : u = (u.1, 0, 0) := Prod.ext rfl (Prod.ext huy huz)
    rw [hueq, idxFam_tail hu2] at hlt
    rcases Finset.mem_union.mp hc with hcRH | hcT
    · have := (famRH_bounds c hcRH).1; omega
    · obtain ⟨hc2, _, hcy, hcz⟩ := mem_famTail_iff.mp hcT
      have hceq : c = (c.1, 0, 0) := Prod.ext rfl (Prod.ext hcy hcz)
      rw [hceq, idxFam_tail hc2] at hlt
      omega

/-- Any `(0, 0, 0)`-preserving sequence of `t` moves (`2 * t ≤ M - 4`) starting from
`counterexampleFamily M` leaves the configuration unchanged on `{q | q.1 ≤ M - 2 * t}`. -/
private theorem family_moveSeq_prefix_invariant {M : ℕ} (hM : 6 ≤ M) :
    ∀ {t : ℕ} {S : Finset Coord},
      IsMoveSeqPreserving (0, 0, 0) t (counterexampleFamily M) S →
      2 * t ≤ M - 4 →
      ∀ q : Coord, q.1 ≤ (M : ℤ) - 2 * (t : ℤ) → (q ∈ S ↔ q ∈ counterexampleFamily M) := by
  intro t S hseq
  rw [isMoveSeqPreserving_iff] at hseq
  have hidx0 : idxFam (0, 0, 0) = 0 := rfl
  have h000_fam : (0, 0, 0) ∈ counterexampleFamily M :=
    Finset.mem_union_left _ (by decide : (0, 0, 0) ∈ famRoot ∪ famHigh)
  have hstep_inv : ∀ (b : ℤ), 4 ≤ b → b ≤ (M : ℤ) →
      ∀ {S : Finset Coord}, (∀ q : Coord, q.1 ≤ b → (q ∈ S ↔ q ∈ counterexampleFamily M)) →
      ∀ {c c' : Coord}, IsMove S c c' → c ≠ (0, 0, 0) →
      ∀ q : Coord, q.1 ≤ b - 2 → (q ∈ applyMove S c c' ↔ q ∈ counterexampleFamily M) := by
    intro b hb4 hbM S hinv c c' hm hc0 q hqb
    have hcx_gt : b - 1 < c.1 := by
      by_contra hle
      have hc_le : c.1 ≤ b - 1 := by omega
      have hcC : c ∈ counterexampleFamily M := (hinv c (by omega)).mp hm.mem_and_notMem.1
      have hfarC : (b, 0, 0) ∈ counterexampleFamily M :=
        Finset.mem_union_right _ (mem_famTail_iff.mpr ⟨by omega, hbM, rfl, rfl⟩)
      have hfarS : (b, 0, 0) ∈ S := (hinv (b, 0, 0) le_rfl).mpr hfarC
      have hfar_ne : (b, 0, 0) ≠ c := fun h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega
      have h0S : (0, 0, 0) ∈ S := (hinv (0, 0, 0) (by omega)).mpr h000_fam
      have hidx_pos : 0 < idxFam c := by
        by_contra h0
        have heq0 : idxFam c = idxFam (0, 0, 0) := by rw [hidx0]; omega
        exact hc0 (idxFam_inj hcC h000_fam heq0)
      have hidx_lt_far : idxFam c < idxFam (b, 0, 0) := by
        rw [idxFam_tail (by omega)]
        rcases Finset.mem_union.mp hcC with hcRH | hcT
        · have := (famRH_bounds c hcRH).1; omega
        · obtain ⟨hc2, _, hcy, hcz⟩ := mem_famTail_iff.mp hcT
          have hceq : c = (c.1, 0, 0) := Prod.ext rfl (Prod.ext hcy hcz)
          rw [hceq, idxFam_tail hc2]; omega
      let A := (S.erase c).filter fun x ↦ x.1 ≤ b ∧ idxFam x < idxFam c
      let B := (S.erase c).filter fun x ↦ ¬ (x.1 ≤ b ∧ idxFam x < idxFam c)
      have hunion : S.erase c = A ∪ B := by
        ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          by_cases h : x.1 ≤ b ∧ idxFam x < idxFam c
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      apply not_isConnected_of_partition (S := S.erase c) (A := A) (B := B) hunion
        ⟨(0, 0, 0), Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hc0.symm, h0S⟩, by omega, by rw [hidx0]; exact hidx_pos⟩⟩
        ⟨(b, 0, 0), Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hfar_ne, hfarS⟩, fun h ↦ by omega⟩⟩
        (by rw [Finset.disjoint_left]; intro x hxA hxB
            exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2)
        ?_ (isMove_iff.mp hm).2
      rw [setsAdj_iff]
      rintro ⟨u, huA, v, hvB, huv⟩
      obtain ⟨huE, hub, huIdx⟩ := Finset.mem_filter.mp huA
      obtain ⟨hvE, hvNot⟩ := Finset.mem_filter.mp hvB
      have huC : u ∈ counterexampleFamily M := (hinv u hub).mp (Finset.mem_of_mem_erase huE)
      have hu_xle : u.1 ≤ b - 1 := by
        have := fam_x_le_of_idx_lt huC hcC huIdx
        omega
      have hv_xle : v.1 ≤ b := by
        have hga := (gridAdj_iff u v).mp huv
        have h1 := abs_nonneg (u.2.1 - v.2.1); have h2 := abs_nonneg (u.2.2 - v.2.2)
        have h3 : |u.1 - v.1| ≤ 1 := by omega
        linarith [(abs_le.mp h3).1]
      have hvC : v ∈ counterexampleFamily M := (hinv v hv_xle).mp (Finset.mem_of_mem_erase hvE)
      have hv_ne : v ≠ c := (Finset.mem_erase.mp hvE).1
      have hst := idxFam_step huC hvC huv
      have hv_ne_idx : idxFam v ≠ idxFam c := fun heq ↦ hv_ne (idxFam_inj hvC hcC heq)
      exact hvNot ⟨hv_xle, by omega⟩
    have hc'x_gt : b - 2 < c'.1 := by
      have hd := hm.coord_diff_le_one.1
      linarith [(abs_le.mp hd).1]
    rw [mem_applyMove]
    have hq_ne_c' : q ≠ c' := fun h ↦ by rw [h] at hqb; omega
    have hq_ne_c : q ≠ c := fun h ↦ by rw [h] at hqb; omega
    simp only [hq_ne_c', hq_ne_c, false_or, ne_eq, not_false_eq_true, true_and]
    exact hinv q (by omega)
  have hgen : ∀ {k : ℕ} {S₁ S₂ : Finset Coord} (b : ℤ),
      IsMoveSeqWhere (fun _ c _ ↦ c ≠ (0, 0, 0)) k S₁ S₂ →
      (∀ q : Coord, q.1 ≤ b → (q ∈ S₁ ↔ q ∈ counterexampleFamily M)) →
      4 + 2 * (k : ℤ) ≤ b → b ≤ (M : ℤ) →
      ∀ q : Coord, q.1 ≤ b - 2 * (k : ℤ) → (q ∈ S₂ ↔ q ∈ counterexampleFamily M) := by
    intro k S₁ S₂ b hw
    induction hw generalizing b with
    | refl S =>
      intro hinv _ _ q hq; simpa using hinv q (by omega)
    | @step m S₁ S₂ S₃ c c' hm hpred hEq hrest ih =>
      intro hinv hb1 hb2 q hq
      have hinv' := hstep_inv b (by omega) hb2 hinv hm hpred
      subst hEq
      exact ih (b - 2) hinv' (by omega) (by omega) q (by push_cast at hq; omega)
  intro ht q hq
  exact hgen (M : ℤ) hseq (fun _ _ ↦ Iff.rfl) (by omega) le_rfl q hq

/-- Core structural properties of `counterexampleFamily M` (`M ≥ 6`), shared by
`disproof_low_component_size_bound` and `disproof_lemma_j_sum_of_coords`. -/
private theorem counterexampleFamily_properties {M : ℕ} (hM : 6 ≤ M) :
    let C := counterexampleFamily M
    let P : Subpillar := ⟨2, 0, 1, 4, by omega⟩
    IsValidConfig C ∧ ¬ IsFinished C ∧ ¬ AdmitsAtoE C ∧
    (∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C) ∧
    ∃ (R L : LowComp C),
      lowCompCubes C L = famTail M ∧
      IsRoot C R ∧
      IsLocallyFurthest C R (.inl L) ∧
      (lowHighGraph C).dist (.inl R) (.inl L) = 2 ∧
      IsClearLow C R L ∧
      IsClearingSubpillar C L P ∧
      ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∉ C) ∧
      configPotential C - configPotential (shove C P 2 1) = 38 ∧
      repairedConfigPotential C - repairedConfigPotential (shove C P 2 1) = 104 := by
  dsimp only
  let C := counterexampleFamily M
  let P : Subpillar := ⟨2, 0, 1, 4, by omega⟩
  have hidx0 : idxFam (0, 0, 0) = 0 := rfl
  have hRH_conn : IsConnected (famRoot ∪ famHigh) := by
    have hlist : famRoot ∪ famHigh =
        ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (2, 2, 0),
          (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 1, 4),
          (2, 0, 4), (2, 0, 3), (2, 0, 2), (2, 0, 1)] : List Coord).toFinset := by decide
    rw [hlist]; exact isConnected_of_list_decide (by decide) (by decide)
  have hTail_conn : IsConnected (famTail M) := by
    have h2 : (2, 0, 0) ∈ famTail M := mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩
    rw [isConnected_iff]
    have : Nonempty ↥(famTail M) := ⟨⟨(2, 0, 0), h2⟩⟩
    have hreach : ∀ (n : ℕ) (hn : 2 + (n : ℤ) ≤ M),
        (configGraph (famTail M)).Reachable ⟨(2, 0, 0), h2⟩
          ⟨(2 + n, 0, 0), mem_famTail_iff.mpr ⟨by omega, hn, rfl, rfl⟩⟩ := by
      intro n
      induction n with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hstep : (configGraph (famTail M)).Adj
            ⟨(2 + k, 0, 0), mem_famTail_iff.mpr ⟨by omega, by omega, rfl, rfl⟩⟩
            ⟨(2 + (k + 1 : ℕ), 0, 0), mem_famTail_iff.mpr ⟨by omega, hk, rfl, rfl⟩⟩ := by
          rw [configGraph_adj, gridAdj_iff]; dsimp; ring_nf; norm_num
        exact (ih (by omega)).trans hstep.reachable
    refine ⟨fun a b ↦ ?_⟩
    have hto : ∀ x : ↥(famTail M), (configGraph (famTail M)).Reachable ⟨(2, 0, 0), h2⟩ x := by
      intro ⟨x, hx⟩
      obtain ⟨hx2, hxM, hxy, hxz⟩ := mem_famTail_iff.mp hx
      have h := hreach (x.1 - 2).toNat (by omega)
      have heq : (⟨(2 + ((x.1 - 2).toNat : ℤ), 0, 0),
          mem_famTail_iff.mpr ⟨by omega, by omega, rfl, rfl⟩⟩ : ↥(famTail M)) = ⟨x, hx⟩ := by
        apply Subtype.ext; rcases x with ⟨xx, xy, xz⟩; simp only [Prod.mk.injEq]
        dsimp at hx2 hxy hxz; omega
      rwa [heq] at h
    exact (hto a).symm.trans (hto b)
  have hC_conn : IsConnected C :=
    isConnected_union hRH_conn hTail_conn (Or.inr (setsAdj_iff.mpr
      ⟨(2, 0, 1), by decide, (2, 0, 0), mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
  have hnn : IsNonneg C := by
    rw [isNonneg_iff]; intro c hc
    rcases Finset.mem_union.mp hc with hcRH | hcT
    · have hb := famRH_bounds c hcRH; exact ⟨hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    · obtain ⟨h1, _, h3, h4⟩ := mem_famTail_iff.mp hcT; omega
  have hcard : 2 ≤ C.card := by
    have hsub : ({(0, 0, 0), (0, 1, 0)} : Finset Coord) ⊆ C := fun x hx ↦
      Finset.mem_union_left _
        ((by decide : ({(0, 0, 0), (0, 1, 0)} : Finset Coord) ⊆ famRoot ∪ famHigh) hx)
    exact le_trans (by decide : 2 ≤ ({(0, 0, 0), (0, 1, 0)} : Finset Coord).card)
      (Finset.card_le_card hsub)
  have hval : IsValidConfig C := isValidConfig_iff.mpr ⟨hC_conn, hcard, hnn⟩
  have h100not : (1, 0, 0) ∉ C := by
    intro h
    rcases Finset.mem_union.mp h with hRH | hT
    · exact (by decide : (1, 0, 0) ∉ famRoot ∪ famHigh) hRH
    · have := (mem_famTail_iff.mp hT).1; dsimp at this; omega
  have hM00C : ((M : ℤ), 0, 0) ∈ C :=
    Finset.mem_union_right _ (mem_famTail_iff.mpr ⟨by omega, le_rfl, rfl, rfl⟩)
  have h000C : (0, 0, 0) ∈ C :=
    Finset.mem_union_left _ (by decide : (0, 0, 0) ∈ famRoot ∪ famHigh)
  have hunfin : ¬ IsFinished C := fun hf ↦
    h100not ((isFinishedCube_iff.mp (isFinished_iff.mp hf ((M : ℤ), 0, 0) hM00C)) 1 0 0
      (by norm_num) (by dsimp; omega) le_rfl le_rfl le_rfl le_rfl)
  -- Cut lemma for interior cubes of `counterexampleFamily M`.
  have hcut_sub : ∀ {S : Finset Coord} {c : Coord}, c ∈ C → c ∈ S →
      c ≠ (0, 0, 0) → c ≠ ((M : ℤ), 0, 0) → (0, 0, 0) ∉ S → ((M : ℤ), 0, 0) ∉ S →
      ¬ IsConnected (C \ S) := by
    intro S c hcC hcS hc0 hcM h0not hMnot
    have hk_pos : 0 < idxFam c := by
      by_contra h0
      exact hc0 (idxFam_inj hcC h000C (by rw [hidx0]; omega))
    have hk_lt : idxFam c < idxFam ((M : ℤ), 0, 0) := by
      rw [idxFam_tail (by omega)]
      rcases Finset.mem_union.mp hcC with hcRH | hcT
      · have := (famRH_bounds c hcRH).1; omega
      · obtain ⟨hc2, hcMle, hcy, hcz⟩ := mem_famTail_iff.mp hcT
        have hceq : c = (c.1, 0, 0) := Prod.ext rfl (Prod.ext hcy hcz)
        have hcx_lt : c.1 < M := lt_of_le_of_ne hcMle fun heq ↦ hcM (by rw [hceq, heq])
        rw [hceq, idxFam_tail hc2]; omega
    refine not_isConnected_of_rank_gap idxFam (k := idxFam c) (a := (0, 0, 0))
      (b := ((M : ℤ), 0, 0)) (Finset.mem_sdiff.mpr ⟨h000C, h0not⟩)
      (Finset.mem_sdiff.mpr ⟨hM00C, hMnot⟩)
      (by rw [hidx0]; exact hk_pos) hk_lt ?_ ?_
    · intro x hx heq
      obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp hx
      exact hxS (idxFam_inj hxC hcC heq ▸ hcS)
    · intro u hu v hv huv
      exact idxFam_step (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv
  have hcut_cube : ∀ c ∈ C, c ≠ (0, 0, 0) → c ≠ ((M : ℤ), 0, 0) → ¬ IsConnected (C.erase c) := by
    intro c hc hc0 hcM
    rw [show C.erase c = C \ {c} by ext x; simp [and_comm]]
    exact hcut_sub hc (Finset.mem_singleton_self c) hc0 hcM
      (by simp [hc0.symm]) (by simp [hcM.symm])
  -- Helper: `(x, y, 1) ∉ C` for `(0,0)`, `(0,1)`, `(M,0)`, `(M-1,0)`.
  have hnot_z1 : ∀ x y : ℤ, (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨
      (x = M ∧ y = 0) ∨ (x = (M : ℤ) - 1 ∧ y = 0) → (x, y, 1) ∉ C := by
    intro x y hcase hm
    rcases Finset.mem_union.mp hm with hRH | hT
    · have hb := famRH_bounds (x, y, 1) hRH
      dsimp only at hb
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (by decide : (0, 0, 1) ∉ famRoot ∪ famHigh) hRH
      · exact (by decide : (0, 1, 1) ∉ famRoot ∪ famHigh) hRH
      · omega
      · omega
    · have := (mem_famTail_iff.mp hT).2.2.2; dsimp at this; omega
  -- `¬ AdmitsAtoE C`
  have hnoAE : ¬ AdmitsAtoE C := by
    rw [admitsAtoE_iff]
    rintro ⟨Q, hQsub, hQnc, hop⟩
    have hQsubC := hQsub.subset
    have hQ_end : Q.cubes = {(0, 0, 0)} ∨ Q.cubes = {((M : ℤ), 0, 0)} := by
      by_cases h0 : (0, 0, 0) ∈ Q.cubes
      · left
        have h0c := (Subpillar.mem_cubes_iff Q (0, 0, 0)).mp h0
        dsimp only at h0c
        have hzt0 : Q.zt = 0 := by
          by_contra hne
          exact hnot_z1 0 0 (Or.inl ⟨rfl, rfl⟩) (hQsubC ((Subpillar.mem_cubes_iff Q (0, 0, 1)).mpr
            ⟨h0c.1, h0c.2.1, by dsimp; omega, by dsimp; omega⟩))
        have hzb0 : Q.zb = 0 := by
          have := (hval.nonneg.mem (hQsubC Q.bottom_mem_cubes)).2.2; dsimp at this; omega
        ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, by omega⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega, by omega⟩⟩
      · by_cases hMe : ((M : ℤ), 0, 0) ∈ Q.cubes
        · right
          have hMc := (Subpillar.mem_cubes_iff Q ((M : ℤ), 0, 0)).mp hMe
          dsimp only at hMc
          have hzt0 : Q.zt = 0 := by
            by_contra hne
            exact hnot_z1 M 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              (hQsubC ((Subpillar.mem_cubes_iff Q ((M : ℤ), 0, 1)).mpr
                ⟨hMc.1, hMc.2.1, by dsimp; omega, by dsimp; omega⟩))
          have hzb0 : Q.zb = 0 := by
            have := (hval.nonneg.mem (hQsubC Q.bottom_mem_cubes)).2.2; dsimp at this; omega
          ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, by omega⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega, by omega⟩⟩
        · exfalso
          obtain ⟨q, hqQ⟩ := Q.cubes_nonempty
          exact hcut_sub (hQsubC hqQ) hqQ (fun h ↦ h0 (h ▸ hqQ)) (fun h ↦ hMe (h ▸ hqQ)) h0 hMe
            (hQnc.connected_of_nonempty ⟨(0, 0, 0), Finset.mem_sdiff.mpr ⟨h000C, h0⟩⟩)
    have hQz0 : Q.zb = 0 ∧ Q.zt = 0 := by
      rcases hQ_end with h | h <;>
      · have h2 := Q.bottom_mem_cubes; rw [h, Finset.mem_singleton] at h2
        have h3 := Q.top_mem_cubes; rw [h, Finset.mem_singleton] at h3
        simp only [Prod.mk.injEq] at h2 h3; exact ⟨h2.2.2, h3.2.2⟩
    have hQ_adj_z0 : ∀ P' : Subpillar, IsSideAdjSubpillar C Q P' → P'.zb = 0 ∧ P'.zt = 0 := by
      intro P' hP'
      obtain ⟨hP'p, _, hsets⟩ := isSideAdjPillar_iff.mp hP'
      obtain ⟨p, hpQ, q, hqP', hpq⟩ := setsAdj_iff.mp hsets
      have hqC := hP'p.subset hqP'
      have hq_eq : q = (0, 1, 0) ∨ q = ((M : ℤ) - 1, 0, 0) := by
        rcases hQ_end with h | h <;> rw [h, Finset.mem_singleton] at hpQ <;> subst hpQ
        · left
          rcases Finset.mem_union.mp hqC with hRH | hT
          · exact (by decide : ∀ x ∈ famRoot ∪ famHigh,
              |(0 : ℤ) - x.1| + |(0 : ℤ) - x.2.1| + |(0 : ℤ) - x.2.2| = 1 → x = (0, 1, 0))
              q hRH ((gridAdj_iff _ _).mp hpq)
          · exfalso
            obtain ⟨hq2, _, hqy, hqz⟩ := mem_famTail_iff.mp hT
            have hga := (gridAdj_iff _ _).mp hpq
            dsimp at hga; rw [hqy, hqz] at hga; norm_num at hga
            have : |q.1| = q.1 := abs_of_nonneg (by omega)
            omega
        · right
          rcases Finset.mem_union.mp hqC with hRH | hT
          · exfalso
            have hb := famRH_bounds q hRH
            have hga := (gridAdj_iff _ _).mp hpq
            have h1 : |(M : ℤ) - q.1| = (M : ℤ) - q.1 := abs_of_nonneg (by omega)
            have h2 := abs_nonneg ((0 : ℤ) - q.2.1); have h3 := abs_nonneg ((0 : ℤ) - q.2.2)
            dsimp at hga; omega
          · obtain ⟨hq2, hqM, hqy, hqz⟩ := mem_famTail_iff.mp hT
            have hga := (gridAdj_iff _ _).mp hpq
            dsimp at hga; rw [hqy, hqz] at hga; norm_num at hga
            have : |(M : ℤ) - q.1| = (M : ℤ) - q.1 := abs_of_nonneg (by omega)
            exact Prod.ext (by omega) (Prod.ext hqy hqz)
      have hqc := (Subpillar.mem_cubes_iff P' q).mp hqP'
      have hzb0 : P'.zb = 0 := by
        have := (hval.nonneg.mem (hP'p.subset P'.bottom_mem_cubes)).2.2
        dsimp at this; rcases hq_eq with rfl | rfl <;> (dsimp at hqc; omega)
      have hzt0 : P'.zt = 0 := by
        rcases hq_eq with rfl | rfl
        · dsimp only at hqc
          by_contra hne
          exact hnot_z1 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (hP'p.subset
            ((Subpillar.mem_cubes_iff P' (0, 1, 1)).mpr
              ⟨hqc.1, hqc.2.1, by dsimp; omega, by dsimp; omega⟩))
        · dsimp only at hqc
          by_contra hne
          exact hnot_z1 ((M : ℤ) - 1) 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (hP'p.subset
            ((Subpillar.mem_cubes_iff P' ((M : ℤ) - 1, 0, 1)).mpr
              ⟨hqc.1, hqc.2.1, by dsimp; omega, by dsimp; omega⟩))
      exact ⟨hzb0, hzt0⟩
    rcases hop with hA | hB | hC | hD | hE
    · obtain ⟨P', htop, hle⟩ := appliesA_iff.mp hA
      have := hQ_adj_z0 P' (isTopmostAdjPillar_iff.mp htop).1; omega
    · obtain ⟨P', hadj, hlt, _⟩ := appliesB_iff.mp hB
      have := hQ_adj_z0 P' hadj; omega
    · obtain ⟨_, P', hadj, hlt⟩ := appliesC_iff.mp hC
      have := hQ_adj_z0 P' hadj; omega
    · obtain ⟨_, _, _, _, hpos⟩ := appliesD_iff.mp hD; omega
    · obtain ⟨_, P', hadj, hlt, _, _⟩ := appliesE_iff.mp hE
      have := hQ_adj_z0 P' hadj; omega
  -- `¬ AppliesFWith pot C` for every `pot`
  have hnoF : ∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C := by
    intro pot hF
    obtain ⟨c, hcH, c', hm, _, _⟩ := appliesFWith_iff.mp hF
    obtain ⟨hcC, hcz⟩ := mem_highCubes.mp hcH
    exact hcut_cube c hcC (fun h ↦ by rw [h] at hcz; dsimp at hcz; omega)
      (fun h ↦ by rw [h] at hcz; dsimp at hcz; omega) (isMove_iff.mp hm).2
  -- Components `R`, `L`, `H`
  have hlow_eq : lowCubes C = famRoot ∪ famTail M := by
    ext c; rw [mem_lowCubes]; constructor
    · rintro ⟨hc, hz⟩
      rcases Finset.mem_union.mp hc with hRH | hT
      · exact Finset.mem_union_left _
          ((by decide : ∀ x ∈ famRoot ∪ famHigh, x.2.2 = 0 → x ∈ famRoot) c hRH hz)
      · exact Finset.mem_union_right _ hT
    · intro hc
      rcases Finset.mem_union.mp hc with hR | hT
      · have h1 := (by decide : ∀ x ∈ famRoot, x ∈ famRoot ∪ famHigh ∧ x.2.2 = 0) c hR
        exact ⟨Finset.mem_union_left _ h1.1, h1.2⟩
      · exact ⟨Finset.mem_union_right _ hT, (mem_famTail_iff.mp hT).2.2.2⟩
  have hhigh_eq : highCubes C = famHigh := by
    ext c; rw [mem_highCubes]; constructor
    · rintro ⟨hc, hz⟩
      rcases Finset.mem_union.mp hc with hRH | hT
      · exact (by decide : ∀ x ∈ famRoot ∪ famHigh, 0 < x.2.2 → x ∈ famHigh) c hRH hz
      · exfalso; have := (mem_famTail_iff.mp hT).2.2.2; omega
    · intro hcH
      have h1 := (by decide : ∀ x ∈ famHigh, x ∈ famRoot ∪ famHigh ∧ 0 < x.2.2) c hcH
      exact ⟨Finset.mem_union_left _ h1.1, h1.2⟩
  have hR_conn : IsConnected famRoot := by
    rw [show famRoot = ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0),
      (2, 2, 0)] : List Coord).toFinset by decide]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hH_conn : IsConnected famHigh := by
    rw [show famHigh = ([(2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 1, 4),
      (2, 0, 4), (2, 0, 3), (2, 0, 2), (2, 0, 1)] : List Coord).toFinset by decide]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hRT_disj : Disjoint famRoot (famTail M) := by
    rw [Finset.disjoint_left]; intro c hcR hcT
    have hT := mem_famTail_iff.mp hcT
    have := (by decide : ∀ x ∈ famRoot, x.1 < 2 ∨ x.2.1 ≠ 0) c hcR; omega
  have hRT_noadj : ¬ SetsAdj famRoot (famTail M) := by
    rw [setsAdj_iff]; rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨hv2, _, hvy, hvz⟩ := mem_famTail_iff.mp hv
    have hga := (gridAdj_iff u v).mp huv
    have hub : 0 ≤ u.1 ∧ u.1 ≤ 2 ∧ 0 ≤ u.2.1 ∧ 2 ≤ (2 - u.1) + u.2.1 :=
      (by decide : ∀ x ∈ famRoot, 0 ≤ x.1 ∧ x.1 ≤ 2 ∧ 0 ≤ x.2.1 ∧ 2 ≤ (2 - x.1) + x.2.1) u hu
    have h1 : |u.1 - v.1| = v.1 - u.1 := by rw [abs_sub_comm, abs_of_nonneg (by omega)]
    have h2 : |u.2.1 - v.2.1| = u.2.1 := by rw [hvy, sub_zero, abs_of_nonneg (by omega)]
    have h3 := abs_nonneg (u.2.2 - v.2.2)
    omega
  have h000_low : (0, 0, 0) ∈ lowCubes C := by
    rw [hlow_eq]; exact Finset.mem_union_left _ (by decide)
  have h200_low : (2, 0, 0) ∈ lowCubes C := by
    rw [hlow_eq]; exact Finset.mem_union_right _ (mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩)
  have h221_high : (2, 2, 1) ∈ highCubes C := by rw [hhigh_eq]; decide
  let R : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(0, 0, 0), h000_low⟩
  let L : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(2, 0, 0), h200_low⟩
  let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨(2, 2, 1), h221_high⟩
  have hno_walk_RT : ∀ (a b : ↥(lowCubes C)) (p : (configGraph (lowCubes C)).Walk a b),
      a.1 ∈ famRoot → b.1 ∉ famTail M := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact Finset.disjoint_left.mp hRT_disj ha hb
    | @cons x y z hxy _ ih =>
      intro hx
      have hy : y.1 ∈ famRoot ∪ famTail M := hlow_eq ▸ y.2
      rcases Finset.mem_union.mp hy with hyR | hyT
      · exact ih hyR
      · exact (hRT_noadj (setsAdj_iff.mpr ⟨x.1, hx, y.1, hyT, (configGraph_adj _ _).mp hxy⟩)).elim
  have hR_cubes : lowCompCubes C R = famRoot := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcT
      · exact hcR
      · exfalso
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp.symm
        exact hno_walk_RT _ _ w (show (0, 0, 0) ∈ famRoot by decide) hcT
    · intro hcR
      have hsub : famRoot ⊆ lowCubes C := by rw [hlow_eq]; exact Finset.subset_union_left
      refine ⟨hsub hcR, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcR (by decide)
        (hR_conn.preconnected ⟨c, hcR⟩ ⟨(0, 0, 0), by decide⟩)
  have hL_cubes : lowCompCubes C L = famTail M := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcT
      · exfalso
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp
        exact hno_walk_RT _ _ w hcR
          (show (2, 0, 0) ∈ famTail M from mem_famTail_iff.mpr ⟨le_rfl, by dsimp; omega, rfl, rfl⟩)
      · exact hcT
    · intro hcT
      have hsub : famTail M ⊆ lowCubes C := by rw [hlow_eq]; exact Finset.subset_union_right
      refine ⟨hsub hcT, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcT
        (mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩)
        (hTail_conn.preconnected ⟨c, hcT⟩
          ⟨(2, 0, 0), mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩⟩)
  have hH_cubes : highCompCubes C H = famHigh := by
    ext c; rw [mem_highCompCubes_iff]
    constructor
    · rintro ⟨hc, _⟩; exact hhigh_eq ▸ hc
    · intro hcH
      have hsub : famHigh ⊆ highCubes C := by rw [hhigh_eq]
      refine ⟨hsub hcH, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcH (by decide)
        (hH_conn.preconnected ⟨c, hcH⟩ ⟨(2, 2, 1), by decide⟩)
  have hL_ne_R : L ≠ R := fun heq ↦ by
    have : (2, 0, 0) ∈ famRoot := by
      rw [← hR_cubes, ← heq, hL_cubes]; exact mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩
    exact (by decide : (2, 0, 0) ∉ famRoot) this
  have hV_cases : ∀ v : LowHighVertex C, v = .inl R ∨ v = .inl L ∨ v = .inr H := by
    intro v
    cases v with
    | inl L' =>
      obtain ⟨c, hcL'⟩ := (isConnected_lhCubes (.inl L')).nonempty
      rw [lhCubes_inl] at hcL'
      obtain ⟨hc, hcomp⟩ := mem_lowCompCubes_iff.mp hcL'
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcT
      · left; congr 1; exact hcomp.symm.trans (mem_lowCompCubes_iff.mp (hR_cubes.symm ▸ hcR)).2
      · right; left; congr 1
        exact hcomp.symm.trans (mem_lowCompCubes_iff.mp (hL_cubes.symm ▸ hcT)).2
    | inr H' =>
      obtain ⟨c, hcH'⟩ := (isConnected_lhCubes (.inr H')).nonempty
      rw [lhCubes_inr] at hcH'
      obtain ⟨hc, hcomp⟩ := mem_highCompCubes_iff.mp hcH'
      right; right; congr 1
      exact hcomp.symm.trans (mem_highCompCubes_iff.mp (hH_cubes.symm ▸ (hhigh_eq ▸ hc))).2
  have hadj_RH : (lowHighGraph C).Adj (.inl R) (.inr H) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inl, lhCubes_inr, hR_cubes, hH_cubes]
      exact setsAdj_iff.mpr ⟨(2, 2, 0), by decide, (2, 2, 1), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hadj_HL : (lowHighGraph C).Adj (.inr H) (.inl L) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inr, lhCubes_inl, hH_cubes, hL_cubes]
      exact setsAdj_iff.mpr ⟨(2, 0, 1), by decide, (2, 0, 0),
        mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hG := lowHighGraph_connected hval.connected hval.nonneg
  have hdist_RH : (lowHighGraph C).dist (.inl R) (.inr H) = 1 := by
    have hle : (lowHighGraph C).dist (.inl R) (.inr H) ≤ 1 := by
      simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_RH SimpleGraph.Walk.nil)
    have hpos := simpleGraph_dist_pos_of_ne hG
      (by simp : (.inl R : LowHighVertex C) ≠ .inr H)
    omega
  have hdist_RL : (lowHighGraph C).dist (.inl R) (.inl L) = 2 := by
    have hle : (lowHighGraph C).dist (.inl R) (.inl L) ≤ 2 := by
      simpa using SimpleGraph.dist_le
        (SimpleGraph.Walk.cons hadj_RH (SimpleGraph.Walk.cons hadj_HL SimpleGraph.Walk.nil))
    have hpos := simpleGraph_dist_pos_of_ne hG
      (by simp [hL_ne_R.symm] : (.inl R : LowHighVertex C) ≠ .inl L)
    have hne1 := simpleGraph_dist_ne_one_of_not_adj hG (not_lowHighGraph_adj_inl R L)
    omega
  have hfurL : IsLocallyFurthest C R (.inl L) := by
    rw [isLocallyFurthest_iff]; intro v hadj
    rcases hV_cases v with rfl | rfl | rfl
    · exact (not_lowHighGraph_adj_inl L R hadj).elim
    · exact ((lowHighGraph C).ne_of_adj hadj rfl).elim
    · rw [hdist_RH, hdist_RL]; omega
  -- Clearing pillar `P = ⟨2, 0, 1, 4⟩`
  have hP_cubes : P.cubes = {(2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4)} := by
    ext ⟨cx, cy, cz⟩
    rw [Subpillar.mem_cubes_iff]
    change cx = 2 ∧ cy = 0 ∧ 1 ≤ cz ∧ cz ≤ 4 ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, h1, h2⟩; omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact ⟨rfl, rfl, by omega, by omega⟩
  have hHT_disj : Disjoint famHigh (famTail M) := by
    rw [Finset.disjoint_left]; intro c hcH hcT
    have h1 := (by decide : ∀ x ∈ famHigh, 0 < x.2.2) c hcH
    have h2 := (mem_famTail_iff.mp hcT).2.2.2; omega
  have hCL_eq : C \ lowCompCubes C L = famRoot ∪ famHigh := by
    rw [hL_cubes]
    ext c; simp only [C, counterexampleFamily, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(hcR | hcH) | hcT, hcNotT⟩
      · exact Or.inl hcR
      · exact Or.inr hcH
      · exact (hcNotT hcT).elim
    · rintro (hcR | hcH)
      · exact ⟨Or.inl (Or.inl hcR), Finset.disjoint_left.mp hRT_disj hcR⟩
      · exact ⟨Or.inl (Or.inr hcH), Finset.disjoint_left.mp hHT_disj hcH⟩
  have hCLP_eq : (C \ lowCompCubes C L) \ P.cubes =
      ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (2, 2, 0),
        (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 1, 4)] : List Coord).toFinset := by
    rw [hCL_eq, hP_cubes]; decide
  have hCLP_conn : IsConnected ((C \ lowCompCubes C L) \ P.cubes) := by
    rw [hCLP_eq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hP_clear : IsClearingSubpillar C L P := by
    refine isClearingPillar_iff.mpr ⟨isPillar_iff.mpr ⟨?_, ?_, ?_⟩,
      isNonCutSet_iff.mpr (Or.inr hCLP_conn), setsAdj_iff.mpr ⟨(2, 0, 0),
        by rw [hL_cubes]; exact mem_famTail_iff.mpr ⟨le_rfl, by omega, rfl, rfl⟩,
        (2, 0, 1), by rw [hP_cubes]; simp, by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
    · rw [hP_cubes, hCL_eq]; decide
    · rw [hCL_eq]; dsimp [P]; decide
    · rw [hCL_eq]; dsimp [P]; decide
  -- All cells of `N` around `P` are absent from `C`.
  have hN_absent : ∀ q : Coord, InClearingNeighborhood C P q → q ∉ C := by
    intro q hN hqC
    obtain ⟨hqz, hqNotP, ⟨p, hpP, hqp⟩, _⟩ := inClearingNeighborhood_iff.mp hN
    rw [hP_cubes] at hpP hqNotP
    have hq_cases : q = (3, 0, 1) ∨ q = (1, 0, 1) ∨ q = (2, 1, 1) ∨ q = (2, -1, 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
      rcases hpP with rfl | rfl | rfl | rfl <;>
        rcases gridAdj_cases (gridAdj_symm hqp) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hqz; try omega)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exfalso; exact hqNotP (by decide)
    rcases Finset.mem_union.mp hqC with hRH | hT
    · rcases hq_cases with rfl | rfl | rfl | rfl
      · exact (by decide : (3, 0, 1) ∉ famRoot ∪ famHigh) hRH
      · exact (by decide : (1, 0, 1) ∉ famRoot ∪ famHigh) hRH
      · exact (by decide : (2, 1, 1) ∉ famRoot ∪ famHigh) hRH
      · exact (by decide : (2, -1, 1) ∉ famRoot ∪ famHigh) hRH
    · have := (mem_famTail_iff.mp hT).2.2.2; omega
  -- Every valid nonnegative move from `L` moves `(M, 0, 0)` to `(M - 1, 1, 0)` or `(M - 1, 0, 1)`.
  have hmove_L_dest : ∀ c ∈ lowCompCubes C L, ∀ c' : Coord,
      IsMove C c c' → IsNonneg (applyMove C c c') →
      c = ((M : ℤ), 0, 0) ∧ (c' = ((M : ℤ) - 1, 1, 0) ∨ c' = ((M : ℤ) - 1, 0, 1)) := by
    intro c hcL c' hm hnn'
    rw [hL_cubes] at hcL
    have hc_eq : c = ((M : ℤ), 0, 0) := by
      by_contra hne
      have hc0 : c ≠ (0, 0, 0) := fun h ↦ by
        have := (mem_famTail_iff.mp hcL).1; rw [h] at this; dsimp at this; omega
      exact hcut_cube c (Finset.mem_union_right _ hcL) hc0 hne (isMove_iff.mp hm).2
    subst hc_eq
    refine ⟨rfl, ?_⟩
    have hc'nn := hnn'.mem (mem_applyMove.mpr (Or.inl rfl))
    have hc'notC := hm.mem_and_notMem.2
    have hadj_M : ∀ a ∈ C, gridAdj ((M : ℤ), 0, 0) a → a = ((M : ℤ) - 1, 0, 0) := by
      intro a haC hMa
      have hga := (gridAdj_iff _ _).mp hMa
      rcases Finset.mem_union.mp haC with hRH | hT
      · exfalso
        have hb := famRH_bounds a hRH
        have h1 : |(M : ℤ) - a.1| = (M : ℤ) - a.1 := abs_of_nonneg (by omega)
        have h2 := abs_nonneg ((0 : ℤ) - a.2.1); have h3 := abs_nonneg ((0 : ℤ) - a.2.2)
        dsimp at hga; omega
      · obtain ⟨ha2, haM, hay, haz⟩ := mem_famTail_iff.mp hT
        dsimp at hga; rw [hay, haz] at hga; norm_num at hga
        have : |(M : ℤ) - a.1| = (M : ℤ) - a.1 := abs_of_nonneg (by omega)
        exact Prod.ext (by omega) (Prod.ext hay haz)
    rcases (isMove_iff.mp hm).1 with hslide | hconv
    · exfalso
      obtain ⟨_, _, a, b, hcyc, haC, hbC⟩ := isSlide_iff.mp hslide
      obtain ⟨hne02, _, hcc', hc'b, hba, hac⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      have ha_eq := hadj_M a haC (gridAdj_symm hac); subst ha_eq
      have hb_eq : b = ((M : ℤ) - 2, 0, 0) := by
        have hga := (gridAdj_iff _ _).mp hba
        rcases Finset.mem_union.mp hbC with hRH | hT
        · exfalso
          have hb := famRH_bounds b hRH
          have h1 : |b.1 - ((M : ℤ) - 1)| = (M : ℤ) - 1 - b.1 := by
            rw [abs_sub_comm, abs_of_nonneg (by omega)]
          have h2 := abs_nonneg (b.2.1 - 0); have h3 := abs_nonneg (b.2.2 - 0)
          dsimp at hga; omega
        · obtain ⟨hb2, hbM, hby, hbz⟩ := mem_famTail_iff.mp hT
          dsimp at hga; rw [hby, hbz] at hga; norm_num at hga
          have hab := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hga
          rcases hab with h1 | h1
          · exfalso; exact hne02 (Prod.ext (by omega) (Prod.ext hby.symm hbz.symm))
          · exact Prod.ext (by omega) (Prod.ext hby hbz)
      subst hb_eq
      rcases gridAdj_cases hcc' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [gridAdj_iff] at hc'b; dsimp at hc'b; ring_nf at hc'b; norm_num at hc'b)
      exact hc'notC (Finset.mem_union_right _ (mem_famTail_iff.mpr ⟨by omega, by omega, rfl, rfl⟩))
    · obtain ⟨_, _, a, b, hcyc, haC, _⟩ := isConvexTransition_iff.mp hconv
      obtain ⟨hne02, _, hca, hac', _, _⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      have ha_eq := hadj_M a haC hca; subst ha_eq
      rcases gridAdj_cases hac' with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; apply hne02; apply Prod.ext
        · dsimp; omega
        · apply Prod.ext <;> rfl
      · exfalso
        exact hc'notC (Finset.mem_union_right _
          (mem_famTail_iff.mpr ⟨by dsimp; omega, by dsimp; omega, rfl, rfl⟩))
      · left; rfl
      · dsimp at hc'nn; omega
      · right; rfl
      · dsimp at hc'nn; omega
  have hnoG : ¬ AppliesG C (lowCompCubes C L) := by
    rw [appliesG_iff, appliesGWith_iff]
    rintro ⟨c, hcL, c', hm, hnn', hpot⟩
    obtain ⟨rfl, rfl | rfl⟩ := hmove_L_dest c hcL c' hm hnn'
    · have hd := configPotential_applyMove hM00C hm.mem_and_notMem.2
      have h1 : cubePotential ((M : ℤ), 0, 0) = M := by
        rw [cubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : cubePotential ((M : ℤ) - 1, 1, 0) = 2 * ((M : ℤ) + 1) := by
        rw [cubePotential_eq, cubeWeight_eval]; norm_num; ring
      omega
    · have hd := configPotential_applyMove hM00C hm.mem_and_notMem.2
      have h1 : cubePotential ((M : ℤ), 0, 0) = M := by
        rw [cubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : cubePotential ((M : ℤ) - 1, 0, 1) = 4 * ((M : ℤ) + 3) := by
        rw [cubePotential_eq, cubeWeight_eval]; norm_num; ring
      omega
  have hnoG_rep : ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) := by
    rw [appliesGWith_iff]
    rintro ⟨c, hcL, c', hm, hnn', hpot⟩
    obtain ⟨rfl, rfl | rfl⟩ := hmove_L_dest c hcL c' hm hnn'
    · have hd := repairedConfigPotential_applyMove hM00C hm.mem_and_notMem.2
      have h1 : repairedCubePotential ((M : ℤ), 0, 0) = M := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : repairedCubePotential ((M : ℤ) - 1, 1, 0) = 2 * ((M : ℤ) + 2) := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num; ring
      omega
    · have hd := repairedConfigPotential_applyMove hM00C hm.mem_and_notMem.2
      have h1 : repairedCubePotential ((M : ℤ), 0, 0) = M := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : repairedCubePotential ((M : ℤ) - 1, 0, 1) = 4 * ((M : ℤ) + 8) := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num; ring
      omega
  -- Exact potential drops for `shove C P 2 1`
  let rem : Finset Coord := {(2, 0, 2), (2, 0, 3), (2, 0, 4)}
  let add : Finset Coord := {(2, 1, 1), (2, 1, 2), (2, 1, 3)}
  have hrem_sub : rem ⊆ C := fun x hx ↦
    Finset.mem_union_left _ ((by decide : rem ⊆ famRoot ∪ famHigh) hx)
  have hadd_disj : Disjoint (C \ rem) add := by
    rw [Finset.disjoint_left]; intro x hxC hxA
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hxC).1 with hRH | hT
    · exact (by decide : Disjoint (famRoot ∪ famHigh) add) |> fun hd ↦
        Finset.disjoint_left.mp hd hRH hxA
    · have h1 := (mem_famTail_iff.mp hT).2.2.2
      have h2 := (by decide : ∀ y ∈ add, 0 < y.2.2) x hxA; omega
  have hshove_eq : shove C P 2 1 = (C \ rem) ∪ add := by
    ext ⟨cx, cy, cz⟩
    rw [mem_shove_iff, Finset.mem_union, Finset.mem_sdiff, hP_cubes]
    simp only [P, rem, add, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨hC, hnotP⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, rfl⟩)
      · left; refine ⟨hC, ?_⟩
        push Not at hnotP ⊢; exact ⟨hnotP.2.1, hnotP.2.2.1, hnotP.2.2.2⟩
      · right; omega
      · left; exact ⟨Finset.mem_union_left _ (by decide), by omega⟩
    · rintro (⟨hC, hnotR⟩ | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩))
      · by_cases h201 : (cx, cy, cz) = (2, 0, 1)
        · exact Or.inr (Or.inr (by simpa [Prod.mk.injEq] using h201))
        · left; refine ⟨hC, ?_⟩
          push Not at hnotR ⊢
          exact ⟨fun h1 h2 h3 ↦ h201 (by simp only [Prod.mk.injEq]; exact ⟨h1, h2, h3⟩), hnotR⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
  have hpot_drop : configPotential C - configPotential (shove C P 2 1) = 38 := by
    rw [configPotential_eq, configPotential_eq, hshove_eq, Finset.sum_union hadd_disj]
    have hs1 := Finset.sum_sdiff hrem_sub (f := cubePotential)
    have hs_rem : ∑ c ∈ rem, cubePotential c = 210 := by
      dsimp only [rem]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [cubePotential_eq, cubeWeight_eval]; norm_num
    have hs_add : ∑ c ∈ add, cubePotential c = 172 := by
      dsimp only [add]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [cubePotential_eq, cubeWeight_eval]; norm_num
    omega
  have hrep_drop : repairedConfigPotential C - repairedConfigPotential (shove C P 2 1) = 104 := by
    rw [repairedConfigPotential_eq, repairedConfigPotential_eq, hshove_eq,
      Finset.sum_union hadd_disj]
    have hs1 := Finset.sum_sdiff hrem_sub (f := repairedCubePotential)
    have hs_rem : ∑ c ∈ rem, repairedCubePotential c = 435 := by
      dsimp only [rem]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    have hs_add : ∑ c ∈ add, repairedCubePotential c = 331 := by
      dsimp only [add]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    omega
  exact ⟨hval, hunfin, hnoAE, hnoF, R, L, hL_cubes,
    isRoot_iff.mpr (fun _ ↦ by rw [hR_cubes]; decide),
    hfurL, hdist_RL, isClearLow_iff.mpr ⟨hCL_eq ▸ hRH_conn, hL_ne_R, P, hP_clear⟩, hP_clear,
    hnoG, hnoG_rep, hN_absent, hpot_drop, hrep_drop⟩

/-- **Refutation of $|L| = O(c_x + c_y)$** (`main.tex:589`): for every constant $K \in \mathbb{N}$,
there exists a valid unfinished configuration admitting no operations (a)–(h) with a clear low
component $L$ and clearing pillar $P = \pillar{2}{0}{1}{4}$ (so $c_x + c_y = 2$ and all cells of
$N$ are absent from $\C$) such that $|L| > K (c_x + c_y + c_z)$. -/
theorem disproof_low_component_size_bound (K : ℕ) :
    ∃ (C : Finset Coord) (R L : LowComp C) (P : Subpillar),
      IsValidConfig C ∧ ¬ IsFinished C ∧ ¬ AdmitsAtoE C ∧
      (∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C) ∧
      IsRoot C R ∧ IsClearLow C R L ∧ IsClearingSubpillar C L P ∧
      ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∉ C) ∧
      (K : ℤ) * (P.x + P.y + P.zt) < ((lowCompCubes C L).card : ℤ) := by
  let M : ℕ := 6 * K + 6
  have hM : 6 ≤ M := by omega
  obtain ⟨hval, hunfin, hnoAE, hnoF, R, L, hL_cubes, hR, _, _, hclear, hP, hnoG, hnoG_rep,
    hN_abs, _, _⟩ := counterexampleFamily_properties hM
  refine ⟨counterexampleFamily M, R, L, ⟨2, 0, 1, 4, by omega⟩,
    hval, hunfin, hnoAE, hnoF, hR, hclear, hP, hnoG, hnoG_rep, hN_abs, ?_⟩
  rw [hL_cubes]
  have hcard : (famTail M).card = M - 1 := by
    rw [famTail, Finset.card_image_of_injective _ (fun a b h ↦ by simpa [Prod.mk.injEq] using h),
      Int.card_Icc]
    omega
  rw [hcard]; dsimp; omega

/-- **Case-2 Disproof of Lemma 12** (`lem:j_sum_of_coords`, `main.tex:577-592`):
For every constant $K \in \mathbb{N}$, there exists a valid unfinished configuration $\C$
satisfying every standing and local hypothesis of Operation (i) (`enum:pillar_j`,
`main.tex:521-535`) — no operations (a)–(e), no operation (f) under any potential, root
$R \ni (0, 0, 0)$, clear low component $L \in \mathcal{U}$ at distance $2$ from $R$ in
$\mathcal{LH}_\C$ admitting no operation (g) under either $\Pi_\C$ or $\widetilde{\Pi}_\C$,
clearing pillar $P = \pillar{2}{0}{1}{4}$ of height $4 \ge 4$ with all cells of $N$ absent from
$\C$ and unique head-adjacent side $(2, 1)$ — such that EVERY origin-preserving move sequence
(`main.tex:557`) from $\C$ to $\mathrm{shove}(\C, P, (2, 1))$ has length
$m > K (\Pi_\C - \Pi_{\C'})$ and $m > K (\widetilde{\Pi}_\C - \widetilde{\Pi}_{\C'})$. -/
theorem disproof_lemma_j_sum_of_coords (K : ℕ) :
    ∃ (C : Finset Coord) (R L : LowComp C) (P : Subpillar),
      IsValidConfig C ∧ ¬ IsFinished C ∧ ¬ AdmitsAtoE C ∧
      (∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C) ∧
      IsRoot C R ∧
      IsLocallyFurthest C R (.inl L) ∧
      (lowHighGraph C).dist (.inl R) (.inl L) = 2 ∧
      IsClearLow C R L ∧
      IsClearingSubpillar C L P ∧
      4 ≤ P.cubes.card ∧
      ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∉ C) ∧
      (2, 1, P.zt) ∈ C ∧
      ∀ m : ℕ, IsMoveSeqPreserving (0, 0, 0) m C (shove C P 2 1) →
        (K : ℤ) * (configPotential C - configPotential (shove C P 2 1)) < (m : ℤ) ∧
        (K : ℤ) * (repairedConfigPotential C - repairedConfigPotential (shove C P 2 1)) <
          (m : ℤ) := by
  let M : ℕ := 208 * K + 6
  have hM : 6 ≤ M := by omega
  obtain ⟨hval, hunfin, hnoAE, hnoF, R, L, _, hR, hfur, hd2, hclear, hP, hnoG, hnoG_rep,
    hN_abs, hdrop1, hdrop2⟩ := counterexampleFamily_properties hM
  let P : Subpillar := ⟨2, 0, 1, 4, by omega⟩
  refine ⟨counterexampleFamily M, R, L, P,
    hval, hunfin, hnoAE, hnoF, hR, hfur, hd2, hclear, hP, ?_, hnoG, hnoG_rep, hN_abs, ?_, ?_⟩
  · have hP_cubes : P.cubes = {(2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4)} := by
      ext ⟨cx, cy, cz⟩
      rw [Subpillar.mem_cubes_iff]
      change cx = 2 ∧ cy = 0 ∧ 1 ≤ cz ∧ cz ≤ 4 ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨rfl, rfl, h1, h2⟩ ↦ by omega,
        fun h ↦ by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, by omega, by omega⟩⟩
    rw [hP_cubes]; decide
  · exact Finset.mem_union_left _ (by decide : (2, 1, 4) ∈ famRoot ∪ famHigh)
  · intro m hm
    have hm_lb : M - 3 ≤ 2 * m := by
      by_contra hlt
      have h2m : 2 * m ≤ M - 4 := by omega
      have hinv := family_moveSeq_prefix_invariant hM hm h2m (2, 0, 4) (by dsimp; omega)
      have hinC : (2, 0, 4) ∈ counterexampleFamily M :=
        Finset.mem_union_left _ (by decide : (2, 0, 4) ∈ famRoot ∪ famHigh)
      have hinS : (2, 0, 4) ∈ shove (counterexampleFamily M) P 2 1 := hinv.mpr hinC
      rw [mem_shove_iff] at hinS
      rcases hinS with ⟨_, hnotP⟩ | h2 | h3
      · exact hnotP ((Subpillar.mem_cubes_iff P (2, 0, 4)).mpr
          ⟨rfl, rfl, by dsimp [P]; omega, le_rfl⟩)
      · dsimp [P] at h2; omega
      · simp only [Prod.mk.injEq, P] at h3; omega
    rw [hdrop1, hdrop2]
    omega

end

end Papers.arxiv_2312_15096
