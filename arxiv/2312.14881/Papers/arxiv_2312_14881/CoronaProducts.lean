module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import Papers.arxiv_2312_14881.CoronaBounds

import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Papers.arxiv_2312_14881.Defs

/-!
# Corona Products with Paths, Cycles, Stars, Spiders, and Caterpillars (`arXiv:2312.14881`)

Formalizes the universal-vertex and corona product theorems for specific graph families in
Section 6 (`May_30_Interval_Coloring.tex:946-1221`) of `arXiv:2312.14881v1`:
- Parameterized and general caterpillar coronas `μ_int(G ⊙ C) ≤ max(2, μ_int(G))`,
- Universal-vertex bounds `μ_int(K_1 ⊙ H) ≤ 2` for paths, cycles, stars, and spiders with at most
  `4` legs,
- Corona product corollaries `μ_int(G ⊙ H) ≤ max(2, μ_int(G))`.

## Source correspondence

Corresponds to Section 6 (`May_30_Interval_Coloring.tex:946-1221`) of `arXiv:2312.14881v1`:
- `\label{thm:universal}` (`May_30_Interval_Coloring.tex:946-1128`):
  `intervalColoringImpropriety_unit_corona_pathGraph_le_two`,
  `intervalColoringImpropriety_unit_corona_cycleGraph_le_two`,
  `intervalColoringImpropriety_unit_corona_starGraph_le_two`,
  `intervalColoringImpropriety_unit_corona_spiderGraph_le_two`.
- `\label{cor:corona_product}` (`May_30_Interval_Coloring.tex:1133-1152`):
  `intervalColoringImpropriety_corona_pathGraph_le`,
  `intervalColoringImpropriety_corona_cycleGraph_le`,
  `intervalColoringImpropriety_corona_starGraph_le`,
  `intervalColoringImpropriety_corona_spiderGraph_le`.
- `\label{thm:caterpillar}` (`May_30_Interval_Coloring.tex:1205-1221`):
  `intervalColoringImpropriety_unit_corona_caterpillarGraph_le_two`,
  `intervalColoringImpropriety_unit_corona_isCaterpillar_le_two`,
  `intervalColoringImpropriety_corona_le_max_two_of_isCaterpillar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Caterpillar coronas, paths, cycles, stars, and spiders (`≤ 4` legs) -/

section UniversalAndCaterpillars

private def catOffset {r : ℕ} (p : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => catOffset p i + (if hi : i < r then p ⟨i, hi⟩ else 0) + 1

private lemma catOffset_zero {r : ℕ} (p : Fin r → ℕ) : catOffset p 0 = 0 := rfl

private lemma catOffset_succ_of_lt {r : ℕ} (p : Fin r → ℕ) {i : ℕ} (hi : i < r) :
    catOffset p (i + 1) = catOffset p i + p ⟨i, hi⟩ + 1 := by
  change catOffset p i + (if h : i < r then p ⟨i, h⟩ else 0) + 1 = _
  simp [hi]

private lemma catOffset_succ_fin {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    catOffset p (i.val + 1) = catOffset p i.val + p i + 1 :=
  catOffset_succ_of_lt p i.isLt

private lemma catOffset_mono {r : ℕ} (p : Fin r → ℕ) :
    ∀ {i j : ℕ}, i ≤ j → catOffset p i ≤ catOffset p j
  | i, 0, hij => by
      have hi0 : i = 0 := by omega
      rw [hi0]
  | i, j + 1, hij => by
      by_cases hle : i ≤ j
      · have ih := catOffset_mono p hle
        change catOffset p i ≤ catOffset p j + _ + 1
        omega
      · have heq : i = j + 1 := by omega
        rw [heq]

private lemma catOffset_pos_of_pos {r : ℕ} (p : Fin r → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ catOffset p i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  change 1 ≤ catOffset p k + _ + 1
  omega

private def catSpokeColor {r : ℕ} (p : Fin r → ℕ) :
    Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℕ
  | .inl i => if i.val = 0 then 1 else catOffset p i.val
  | .inr ⟨i, j⟩ => catOffset p i.val + 1 + j.val

private def catUnitCoronaColor {r : ℕ} (p : Fin r → ℕ) :
    Option (Fin r ⊕ (Σ i : Fin r, Fin (p i))) →
      Option (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℕ
  | none, some v => catSpokeColor p v
  | some v, none => catSpokeColor p v
  | some (.inl i), some (.inl j) => catOffset p (max i.val j.val)
  | some (.inl _), some (.inr ⟨i, j⟩) => catOffset p i.val + 1 + j.val
  | some (.inr ⟨i, j⟩), some (.inl _) => catOffset p i.val + 1 + j.val
  | _, _ => 0

private lemma catUnitCoronaColor_symm {r : ℕ} (p : Fin r → ℕ)
    (a b : Option (Fin r ⊕ (Σ i : Fin r, Fin (p i)))) :
    catUnitCoronaColor p b a = catUnitCoronaColor p a b := by
  rcases a with _ | (i | ⟨i, j⟩) <;> rcases b with _ | (i' | ⟨i', j'⟩) <;>
    simp [catUnitCoronaColor, max_comm]

private lemma catSpokeColor_inj_ne_zero {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ) :
    Set.InjOn (catSpokeColor p)
      {v : Fin r ⊕ (Σ i : Fin r, Fin (p i)) | v ≠ .inl ⟨0, hr⟩} := by
  intro v₁ hv₁ v₂ hv₂ heq
  let blk : Fin r ⊕ (Σ i : Fin r, Fin (p i)) → ℕ
    | .inl i => i.val - 1
    | .inr ⟨i, _⟩ => i.val
  have hblk_lt : ∀ v, v ≠ (.inl ⟨0, hr⟩ : Fin r ⊕ (Σ i : Fin r, Fin (p i))) →
      blk v < r ∧ catOffset p (blk v) < catSpokeColor p v ∧
        catSpokeColor p v ≤ catOffset p (blk v + 1) := by
    rintro (i | ⟨i, j⟩) hne
    · have hi_pos : 1 ≤ i.val := by
        by_contra h0
        exact hne (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
      have hbi : blk (.inl i) = i.val - 1 := rfl
      have hlt_r : i.val - 1 < r := by omega
      have hsucc := catOffset_succ_of_lt p hlt_r
      have heq_off : catOffset p i.val = catOffset p (i.val - 1) + p ⟨i.val - 1, hlt_r⟩ + 1 := by
        rw [← hsucc]
        congr 1
        omega
      have hcol : catSpokeColor p (.inl i) = catOffset p i.val := by
        simp [catSpokeColor]; omega
      refine ⟨hlt_r, ?_, ?_⟩
      · rw [hbi, hcol, heq_off]
        omega
      · rw [hbi, hcol, show i.val - 1 + 1 = i.val by omega]
    · have hbi : blk (.inr ⟨i, j⟩) = i.val := rfl
      have hsucc := catOffset_succ_fin p i
      have hcol : catSpokeColor p (.inr ⟨i, j⟩) = catOffset p i.val + 1 + j.val := rfl
      have hj := j.isLt
      refine ⟨i.isLt, ?_, ?_⟩ <;> rw [hbi, hcol] <;> omega
  obtain ⟨_, hb1_lo, hb1_hi⟩ := hblk_lt v₁ hv₁
  obtain ⟨_, hb2_lo, hb2_hi⟩ := hblk_lt v₂ hv₂
  have hblk_eq : blk v₁ = blk v₂ := by
    rcases Nat.lt_trichotomy (blk v₁) (blk v₂) with hlt | heqb | hgt
    · have hm := catOffset_mono p (by omega : blk v₁ + 1 ≤ blk v₂)
      omega
    · exact heqb
    · have hm := catOffset_mono p (by omega : blk v₂ + 1 ≤ blk v₁)
      omega
  rcases v₁ with i₁ | ⟨i₁, j₁⟩ <;> rcases v₂ with i₂ | ⟨i₂, j₂⟩
  · have hi1 : 1 ≤ i₁.val := by
      by_contra h0; exact hv₁ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    have hi2 : 1 ≤ i₂.val := by
      by_contra h0; exact hv₂ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    change i₁.val - 1 = i₂.val - 1 at hblk_eq
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have hi1 : 1 ≤ i₁.val := by
      by_contra h0; exact hv₁ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    change i₁.val - 1 = i₂.val at hblk_eq
    have hsucc := catOffset_succ_fin p i₂
    have hcol1 : catSpokeColor p (.inl i₁) = catOffset p (i₂.val + 1) := by
      simp [catSpokeColor, show i₁.val = i₂.val + 1 by omega]
    have hcol2 : catSpokeColor p (.inr ⟨i₂, j₂⟩) = catOffset p i₂.val + 1 + j₂.val := rfl
    have hj2 := j₂.isLt
    rw [hcol1, hcol2, hsucc] at heq
    omega
  · have hi2 : 1 ≤ i₂.val := by
      by_contra h0; exact hv₂ (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    change i₁.val = i₂.val - 1 at hblk_eq
    have hsucc := catOffset_succ_fin p i₁
    have hcol2 : catSpokeColor p (.inl i₂) = catOffset p (i₁.val + 1) := by
      simp [catSpokeColor, show i₂.val = i₁.val + 1 by omega]
    have hcol1 : catSpokeColor p (.inr ⟨i₁, j₁⟩) = catOffset p i₁.val + 1 + j₁.val := rfl
    have hj1 := j₁.isLt
    rw [hcol1, hcol2, hsucc] at heq
    omega
  · change i₁.val = i₂.val at hblk_eq
    have hi_eq : i₁ = i₂ := Fin.ext hblk_eq
    subst hi_eq
    change catOffset p i₁.val + 1 + j₁.val = catOffset p i₁.val + 1 + j₂.val at heq
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))

private lemma catSpokeColor_surj {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k < r) {c : ℕ},
      1 ≤ c → c ≤ catOffset p k + p ⟨k, hk⟩ →
        ∃ v : Fin r ⊕ (Σ i : Fin r, Fin (p i)), catSpokeColor p v = c
  | 0, hk, c, hc1, hchi => by
      rw [catOffset_zero, zero_add] at hchi
      exact ⟨.inr ⟨⟨0, hk⟩, ⟨c - 1, by omega⟩⟩, by simp [catSpokeColor, catOffset_zero]; omega⟩
  | k + 1, hk, c, hc1, hchi => by
      have hk_lt : k < r := by omega
      have hsucc := catOffset_succ_of_lt p hk_lt
      by_cases hprev : c ≤ catOffset p k + p ⟨k, hk_lt⟩
      · exact catSpokeColor_surj hr p k hk_lt hc1 hprev
      · by_cases heq : c = catOffset p (k + 1)
        · exact ⟨.inl ⟨k + 1, hk⟩, by simp [catSpokeColor, heq]⟩
        · refine ⟨.inr ⟨⟨k + 1, hk⟩, ⟨c - catOffset p (k + 1) - 1, by omega⟩⟩, ?_⟩
          simp only [catSpokeColor]
          omega

/-- For every `1 ≤ r` and `p : Fin r → ℕ`, `(⊤ : SimpleGraph (Fin 1)).corona (caterpillarGraph p)`
has interval coloring impropriety at most `2`. -/
theorem intervalColoringImpropriety_unit_corona_caterpillarGraph_le_two
    {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ) :
    ((⊤ : SimpleGraph (Fin 1)).corona (caterpillarGraph p)).intervalColoringImpropriety ≤ 2 := by
  rw [(coronaFinOneIsoUnitCorona (caterpillarGraph p)).intervalColoringImpropriety_eq]
  let G := unitCorona (caterpillarGraph p)
  let C : G.EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun a b _ ↦ catUnitCoronaColor p a b)
      (fun a b _ ↦ catUnitCoronaColor_symm p a b)
  refine intervalColoringImpropriety_le (C := C) ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · rcases x with _ | (i | ⟨i, j⟩)
    · let topVal := max 1 (catOffset p (r - 1) + p ⟨r - 1, by omega⟩)
      have hset : C.incidentColorSet none = Set.Icc 1 topVal := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_ | (i | ⟨i, j⟩), hadj, rfl⟩
          · exact False.elim hadj
          · change 1 ≤ catSpokeColor p (.inl i) ∧ catSpokeColor p (.inl i) ≤ topVal
            dsimp only [catSpokeColor, topVal]
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · simp only [hi0, ↓reduceIte]
              have hpos := catOffset_pos_of_pos p (by omega : 1 ≤ i.val)
              have hle := catOffset_mono p (by omega : i.val ≤ r - 1)
              omega
          · change 1 ≤ catSpokeColor p (.inr ⟨i, j⟩) ∧ catSpokeColor p (.inr ⟨i, j⟩) ≤ topVal
            dsimp only [catSpokeColor, topVal]
            have hj := j.isLt
            by_cases hitop : i.val = r - 1
            · have hpr : p i = p ⟨r - 1, by omega⟩ := congrArg p (Fin.ext hitop)
              rw [hitop]
              omega
            · have hsucc := catOffset_succ_fin p i
              have hle := catOffset_mono p (by omega : i.val + 1 ≤ r - 1)
              omega
        · rintro ⟨hc1, hctop⟩
          by_cases hc_eq1 : c = 1
          · subst hc_eq1
            exact ⟨some (.inl ⟨0, hr⟩), trivial, rfl⟩
          · have hle : c ≤ catOffset p (r - 1) + p ⟨r - 1, by omega⟩ := by
              dsimp only [topVal] at hctop
              omega
            obtain ⟨v, hv⟩ := catSpokeColor_surj hr p (r - 1) (by omega) hc1 hle
            exact ⟨some v, trivial, hv⟩
      rw [hset]
      exact Set.ordConnected_Icc
    · let lo := if i.val = 0 then 1 else catOffset p i.val
      let hi := if i.val + 1 < r then catOffset p (i.val + 1)
        else max lo (catOffset p i.val + p i)
      have hset : C.incidentColorSet (some (.inl i)) = Set.Icc lo hi := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        have hsucc := catOffset_succ_fin p i
        have hlo_ge : catOffset p i.val ≤ lo := by
          dsimp only [lo]
          split_ifs with h0
          · rw [h0, catOffset_zero]; omega
          · exact le_rfl
        have hlo_le_off1 : lo ≤ catOffset p (i.val + 1) := by
          dsimp only [lo]
          split_ifs with h0
          · rw [hsucc, h0, catOffset_zero]; omega
          · rw [hsucc]; omega
        constructor
        · rintro ⟨_ | (i' | ⟨i', j'⟩), hadj, rfl⟩
          · change lo ≤ catSpokeColor p (.inl i) ∧ catSpokeColor p (.inl i) ≤ hi
            have heq_lo : catSpokeColor p (.inl i) = lo := rfl
            rw [heq_lo]
            refine ⟨le_rfl, ?_⟩
            dsimp only [hi]
            split_ifs
            · exact hlo_le_off1
            · exact le_max_left _ _
          · have hp_adj : (pathGraph r).Adj i i' := hadj
            rw [pathGraph_adj] at hp_adj
            change lo ≤ catOffset p (max i.val i'.val) ∧ catOffset p (max i.val i'.val) ≤ hi
            rcases hp_adj with hnext | hprev
            · have hmax : max i.val i'.val = i.val + 1 := by omega
              have hlt1 : i.val + 1 < r := by have := i'.isLt; omega
              rw [hmax]
              simp only [hi, hlt1, ↓reduceIte]
              exact ⟨hlo_le_off1, le_rfl⟩
            · have hmax : max i.val i'.val = i.val := by omega
              have hi_pos : i.val ≠ 0 := by omega
              have hlo_eq : lo = catOffset p i.val := by simp [lo, hi_pos]
              rw [hmax, ← hlo_eq]
              refine ⟨le_rfl, ?_⟩
              dsimp only [hi]
              split_ifs
              · exact hlo_le_off1
              · exact le_max_left _ _
          · have hii' : i = i' := hadj
            subst hii'
            change lo ≤ catOffset p i.val + 1 + j'.val ∧ catOffset p i.val + 1 + j'.val ≤ hi
            have hj' := j'.isLt
            refine ⟨?_, ?_⟩
            · dsimp only [lo]
              split_ifs <;> omega
            · dsimp only [hi]
              split_ifs
              · omega
              · have : catOffset p i.val + 1 + j'.val ≤ catOffset p i.val + p i := by omega
                exact this.trans (le_max_right _ _)
        · rintro ⟨hclo, hchi⟩
          by_cases hc_eq_lo : c = lo
          · subst hc_eq_lo
            exact ⟨none, trivial, rfl⟩
          · by_cases hc_leaf : c ≤ catOffset p i.val + p i
            · have hgt : catOffset p i.val < c :=
                lt_of_le_of_lt hlo_ge (lt_of_le_of_ne hclo (Ne.symm hc_eq_lo))
              refine ⟨some (.inr ⟨i, ⟨c - catOffset p i.val - 1, by omega⟩⟩), rfl, ?_⟩
              change catOffset p i.val + 1 + (c - catOffset p i.val - 1) = c
              omega
            · have hlt1 : i.val + 1 < r := by
                by_contra hnot
                simp only [hi, hnot, ↓reduceIte] at hchi
                omega
              simp only [hi, hlt1, ↓reduceIte] at hchi
              have hc_top : c = catOffset p (i.val + 1) := by omega
              subst hc_top
              refine ⟨some (.inl ⟨i.val + 1, hlt1⟩), ?_, ?_⟩
              · change (pathGraph r).Adj i ⟨i.val + 1, hlt1⟩
                rw [pathGraph_adj]
                exact Or.inl rfl
              · change catOffset p (max i.val (i.val + 1)) = catOffset p (i.val + 1)
                rw [max_eq_right (Nat.le_succ _)]
      rw [hset]
      exact Set.ordConnected_Icc
    · have hset : C.incidentColorSet (some (.inr ⟨i, j⟩)) = {catOffset p i.val + 1 + j.val} := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_ | (i' | ⟨i', j'⟩), hadj, rfl⟩
          · rfl
          · rfl
          · exact False.elim hadj
        · intro hc
          exact ⟨none, trivial, hc.symm⟩
      rw [hset]
      exact Set.ordConnected_singleton
  · refine ⟨C.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    rcases x with _ | (i | ⟨i, j⟩)
    · let V' := {v : Fin r ⊕ (Σ i : Fin r, Fin (p i)) | v ≠ .inl ⟨0, hr⟩}
      let S_pos := {v : V' | catSpokeColor p v.1 = c}
      have hS_sub : S_pos.Subsingleton := by
        intro a ha b hb
        exact Subtype.ext (catSpokeColor_inj_ne_zero hr p a.2 b.2 (ha.trans hb.symm))
      have hsub : C.incidentColorNeighbors none c ⊆
          insert (some (.inl ⟨0, hr⟩)) ((fun v : V' ↦ some v.1) '' S_pos) := by
        rintro (_ | v) hv
        · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv
          exact False.elim hadj
        · obtain ⟨_, hcv⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hv
          by_cases hv0 : v = .inl ⟨0, hr⟩
          · subst hv0; exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨⟨v, hv0⟩, hcv, rfl⟩
      have hnc_img : ((fun v : V' ↦ some v.1) '' S_pos).ncard ≤ 1 :=
        (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_one hS_sub.finite).mpr hS_sub)
      calc
        (C.incidentColorNeighbors none c).ncard
            ≤ (insert (some (.inl ⟨0, hr⟩)) ((fun v : V' ↦ some v.1) '' S_pos)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ((fun v : V' ↦ some v.1) '' S_pos).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ 2 := by omega
    · have hsucc := catOffset_succ_fin p i
      let lo := if i.val = 0 then 1 else catOffset p i.val
      by_cases hc_lo : c = lo
      · subst hc_lo
        by_cases hi0 : i.val = 0
        · by_cases hp0 : 0 < p i
          · have hsub : C.incidentColorNeighbors (some (.inl i)) lo ⊆
                {none, some (.inr ⟨i, ⟨0, hp0⟩⟩)} := by
              rintro (_ | (i' | ⟨i', j'⟩)) hz
              · exact Or.inl rfl
              · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
                have hp_adj : (pathGraph r).Adj i i' := hadj
                rw [pathGraph_adj] at hp_adj
                have hi'1 : i'.val = 1 := by omega
                change catOffset p (max i.val i'.val) = lo at hcz
                have hmax : max i.val i'.val = i.val + 1 := by omega
                rw [hmax, hsucc, hi0, catOffset_zero] at hcz
                simp only [lo, hi0, ↓reduceIte] at hcz
                omega
              · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
                have hii' : i = i' := hadj
                subst hii'
                change catOffset p i.val + 1 + j'.val = lo at hcz
                simp only [lo, hi0, ↓reduceIte, catOffset_zero] at hcz
                have hj0 : j' = ⟨0, hp0⟩ := Fin.ext (by dsimp; omega)
                subst hj0
                exact Or.inr rfl
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              ((Set.ncard_insert_le _ _).trans (by simp))
          · let nxt : Option (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
              if h1 : 1 < r then some (.inl ⟨1, h1⟩) else none
            have hsub : C.incidentColorNeighbors (some (.inl i)) lo ⊆ {none, nxt} := by
              rintro (_ | (i' | ⟨i', j'⟩)) hz
              · exact Or.inl rfl
              · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
                have hp_adj : (pathGraph r).Adj i i' := hadj
                rw [pathGraph_adj] at hp_adj
                have hi'1 : i'.val = 1 := by omega
                have h1r : 1 < r := by have := i'.isLt; omega
                have hi'_eq : i' = ⟨1, h1r⟩ := Fin.ext hi'1
                subst hi'_eq
                right
                simp [nxt, h1r]
              · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
                have hii' : i = i' := hadj
                subst hii'
                have := j'.isLt
                omega
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              ((Set.ncard_insert_le _ _).trans (by simp))
        · have hpred_lt : i.val - 1 < r := by omega
          have hsub : C.incidentColorNeighbors (some (.inl i)) lo ⊆
              {none, some (.inl ⟨i.val - 1, hpred_lt⟩)} := by
            rintro (_ | (i' | ⟨i', j'⟩)) hz
            · exact Or.inl rfl
            · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              have hp_adj : (pathGraph r).Adj i i' := hadj
              rw [pathGraph_adj] at hp_adj
              change catOffset p (max i.val i'.val) = lo at hcz
              simp only [lo, hi0, ↓reduceIte] at hcz
              rcases hp_adj with hnext | hprev
              · have hmax : max i.val i'.val = i.val + 1 := by omega
                rw [hmax, hsucc] at hcz
                omega
              · have hi'_eq : i' = ⟨i.val - 1, hpred_lt⟩ := Fin.ext (by dsimp; omega)
                rw [hi'_eq]
                exact Or.inr rfl
            · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              have hii' : i = i' := hadj
              subst hii'
              change catOffset p i.val + 1 + j'.val = lo at hcz
              simp only [lo, hi0, ↓reduceIte] at hcz
              omega
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by simp))
      · have hss : (C.incidentColorNeighbors (some (.inl i)) c).Subsingleton := by
          rintro (_ | (i₁ | ⟨i₁, j₁⟩)) hz₁ (_ | (i₂ | ⟨i₂, j₂⟩)) hz₂
          · rfl
          · obtain ⟨_, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            exact False.elim (hc_lo hc1.symm)
          · obtain ⟨_, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            exact False.elim (hc_lo hc1.symm)
          · obtain ⟨_, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            exact False.elim (hc_lo hc2.symm)
          · obtain ⟨ha1, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            obtain ⟨ha2, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            have hp1 : (pathGraph r).Adj i i₁ := ha1
            have hp2 : (pathGraph r).Adj i i₂ := ha2
            rw [pathGraph_adj] at hp1 hp2
            change catOffset p (max i.val i₁.val) = c at hc1
            change catOffset p (max i.val i₂.val) = c at hc2
            have hi1_gt : i₁.val = i.val + 1 := by
              rcases hp1 with hnext | hprev
              · omega
              · have hmax : max i.val i₁.val = i.val := by omega
                have hi_nz : i.val ≠ 0 := by omega
                rw [hmax] at hc1
                exact False.elim (hc_lo (by simp [lo, hi_nz, hc1]))
            have hi2_gt : i₂.val = i.val + 1 := by
              rcases hp2 with hnext | hprev
              · omega
              · have hmax : max i.val i₂.val = i.val := by omega
                have hi_nz : i.val ≠ 0 := by omega
                rw [hmax] at hc2
                exact False.elim (hc_lo (by simp [lo, hi_nz, hc2]))
            exact congrArg Option.some (congrArg Sum.inl (Fin.ext (hi1_gt.trans hi2_gt.symm)))
          · obtain ⟨ha1, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            obtain ⟨ha2, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            have hp1 : (pathGraph r).Adj i i₁ := ha1
            have hii₂ : i = i₂ := ha2
            subst hii₂
            rw [pathGraph_adj] at hp1
            change catOffset p (max i.val i₁.val) = c at hc1
            change catOffset p i.val + 1 + j₂.val = c at hc2
            have hj2 := j₂.isLt
            rcases hp1 with hnext | hprev
            · have hmax : max i.val i₁.val = i.val + 1 := by omega
              rw [hmax, hsucc] at hc1
              omega
            · have hmax : max i.val i₁.val = i.val := by omega
              rw [hmax] at hc1
              omega
          · obtain ⟨_, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            exact False.elim (hc_lo hc2.symm)
          · obtain ⟨ha1, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            obtain ⟨ha2, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            have hii₁ : i = i₁ := ha1
            subst hii₁
            have hp2 : (pathGraph r).Adj i i₂ := ha2
            rw [pathGraph_adj] at hp2
            change catOffset p i.val + 1 + j₁.val = c at hc1
            change catOffset p (max i.val i₂.val) = c at hc2
            have hj1 := j₁.isLt
            rcases hp2 with hnext | hprev
            · have hmax : max i.val i₂.val = i.val + 1 := by omega
              rw [hmax, hsucc] at hc2
              omega
            · have hmax : max i.val i₂.val = i.val := by omega
              rw [hmax] at hc2
              omega
          · obtain ⟨ha1, hc1⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₁
            obtain ⟨ha2, hc2⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz₂
            have hii₁ : i = i₁ := ha1
            have hii₂ : i = i₂ := ha2
            subst hii₁ hii₂
            change catOffset p i.val + 1 + j₁.val = c at hc1
            change catOffset p i.val + 1 + j₂.val = c at hc2
            exact congrArg Option.some (congrArg Sum.inr
              (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))))
        exact ((Set.ncard_le_one hss.finite).mpr hss).trans (by decide)
    · have hsub : C.incidentColorNeighbors (some (.inr ⟨i, j⟩)) c ⊆
          {none, some (.inl i)} := by
        rintro (_ | (i' | ⟨i', j'⟩)) hz
        · exact Or.inl rfl
        · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
          have hii' : i = i' := hadj
          subst hii'
          exact Or.inr rfl
        · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
          exact False.elim hadj
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))

private def pathGraphIsoCaterpillarZero (k : ℕ) :
    pathGraph k ≃g caterpillarGraph (fun _ : Fin k ↦ 0) where
  toFun := Sum.inl
  invFun
    | .inl i => i
    | .inr ⟨_, j⟩ => Fin.elim0 j
  left_inv _ := rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, j⟩ => Fin.elim0 j
  map_rel_iff' := Iff.rfl

/-- **Universal-Vertex Bound on Paths**: for every `k : ℕ`,
`((⊤ : SimpleGraph (Fin 1)).corona (pathGraph k)).intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_unit_corona_pathGraph_le_two (k : ℕ) :
    ((⊤ : SimpleGraph (Fin 1)).corona (pathGraph k)).intervalColoringImpropriety ≤ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [(coronaFinOneIsoUnitCorona (pathGraph 0)).intervalColoringImpropriety_eq]
    exact (intervalColoringImpropriety_unitCorona_le_natCard (pathGraph 0)).trans (by simp)
  · rw [(Iso.coronaCongr Iso.refl (pathGraphIsoCaterpillarZero k)).intervalColoringImpropriety_eq]
    exact intervalColoringImpropriety_unit_corona_caterpillarGraph_le_two (by omega) _

/-- **Universal-Vertex Bound on Cycles**: for every `k : ℕ`,
`((⊤ : SimpleGraph (Fin 1)).corona (cycleGraph k)).intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_unit_corona_cycleGraph_le_two (k : ℕ) :
    ((⊤ : SimpleGraph (Fin 1)).corona (cycleGraph k)).intervalColoringImpropriety ≤ 2 := by
  by_cases hk3 : 3 ≤ k
  · rw [(coronaFinOneIsoUnitCorona (cycleGraph k)).intervalColoringImpropriety_eq]
    have heq_wheel : unitCorona (cycleGraph k) = wheelGraph k := by
      ext a b
      rcases a with _ | i <;> rcases b with _ | j
      · exact iff_of_false id ((wheelGraph k).loopless.irrefl none)
      · exact iff_of_true trivial (wheelGraph_adj_none_some k j)
      · exact iff_of_true trivial (wheelGraph_adj_some_none k i)
      · exact (wheelGraph_adj_some_some k i j).symm
    rw [heq_wheel]
    exact intervalColoringImpropriety_wheelGraph_le_two hk3
  · rw [(coronaFinOneIsoUnitCorona (cycleGraph k)).intervalColoringImpropriety_eq]
    exact (intervalColoringImpropriety_unitCorona_le_natCard (cycleGraph k)).trans
      (by rw [Nat.card_fin]; omega)

private noncomputable def starGraphIsoOptionFin {W : Type*} [Finite W] (c : W) :
    starGraph c ≃g starGraph (none : Option (Fin (Nat.card {w : W | w ≠ c}))) := by
  classical
  let e : {w : W | w ≠ c} ≃ Fin (Nat.card {w : W | w ≠ c}) := Finite.equivFinOfCardEq rfl
  let equiv : W ≃ Option (Fin (Nat.card {w : W | w ≠ c})) :=
    { toFun := fun w ↦ if h : w = c then none else some (e ⟨w, h⟩)
      invFun := fun
        | none => c
        | some i => (e.symm i).1
      left_inv := fun w ↦ by
        by_cases h : w = c
        · simp [h]
        · dsimp only
          simp only [h, ↓reduceDIte]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨w, h⟩)
      right_inv := fun
        | none => by simp
        | some i => by
          have hne : (e.symm i).1 ≠ c := (e.symm i).2
          dsimp only
          simp only [hne, ↓reduceDIte]
          exact congrArg Option.some (e.apply_symm_apply i) }
  refine { toEquiv := equiv, map_rel_iff' := fun {a b} ↦ ?_ }
  change (starGraph none).Adj (if h : a = c then none else some (e ⟨a, h⟩))
      (if h : b = c then none else some (e ⟨b, h⟩)) ↔ (starGraph c).Adj a b
  rw [starGraph_adj, starGraph_adj]
  by_cases ha : a = c <;> by_cases hb : b = c
  · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
    exact ⟨fun ⟨h, _⟩ ↦ False.elim (h rfl), fun ⟨h, _⟩ ↦ False.elim (h (ha.trans hb.symm))⟩
  · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_right_of_eq_false (eq_false hb)]
    exact ⟨fun _ ↦ ⟨fun hab ↦ hb (hab.symm.trans ha), Or.inl ha⟩,
      fun _ ↦ ⟨(Option.some_ne_none _).symm, Or.inl rfl⟩⟩
  · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_left_of_eq_true (eq_true hb)]
    exact ⟨fun _ ↦ ⟨fun hab ↦ ha (hab.trans hb), Or.inr hb⟩,
      fun _ ↦ ⟨Option.some_ne_none _, Or.inr rfl⟩⟩
  · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb)]
    exact ⟨fun ⟨_, h⟩ ↦ False.elim (h.elim (Option.some_ne_none _) (Option.some_ne_none _)),
      fun ⟨_, h⟩ ↦ False.elim (h.elim ha hb)⟩

/-- **Universal-Vertex Bound on Stars**: for every finite vertex type `W` and center `c : W`,
`((⊤ : SimpleGraph (Fin 1)).corona (starGraph c)).intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_unit_corona_starGraph_le_two {W : Type*} [Finite W] (c : W) :
    ((⊤ : SimpleGraph (Fin 1)).corona (starGraph c)).intervalColoringImpropriety ≤ 2 := by
  let k := Nat.card {w : W | w ≠ c}
  let iso := (starGraphIsoOptionFin c).trans (caterpillarGraphOneIsoStarGraph ![k]).symm
  rw [(Iso.coronaCongr Iso.refl iso).intervalColoringImpropriety_eq]
  exact intervalColoringImpropriety_unit_corona_caterpillarGraph_le_two (by decide) ![k]

private lemma not_adj_leaves_of_connected_three_le {W : Type*} {G : SimpleGraph W}
    (hconn : G.Connected) (hcard3 : 3 ≤ Nat.card W) {u v : W}
    (hu : G.IsLeaf u) (hv : G.IsLeaf v) :
    ¬ G.Adj u v := by
  intro huv
  have hstay : ∀ {x y : W} (q : G.Walk x y),
      x ∈ ({u, v} : Set W) → y ∈ ({u, v} : Set W) := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons a b c hab _ ih =>
      rcases hx with rfl | rfl
      · exact ih (Or.inr (hu.eq_of_adj hab huv))
      · exact ih (Or.inl (hv.eq_of_adj hab huv.symm))
  have hlt : ({u, v} : Set W).ncard < (Set.univ : Set W).ncard := by
    rw [Set.ncard_univ]
    have h2 : ({u, v} : Set W).ncard ≤ 2 :=
      (Set.ncard_insert_le u {v}).trans (by rw [Set.ncard_singleton])
    omega
  have hex : ∃ z : W, z ∉ ({u, v} : Set W) := by
    by_contra hall
    push Not at hall
    have heq : ({u, v} : Set W) = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨z, hz⟩ := hex
  obtain ⟨q⟩ := hconn.preconnected u z
  exact hz (hstay q (Or.inl rfl))

private lemma exists_caterpillarGraph_iso {W : Type*} [Finite W]
    {C : SimpleGraph W} (hcat : C.IsCaterpillar) (hcard3 : 3 ≤ Nat.card W) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (p : Fin r → ℕ), Nonempty (C ≃g caterpillarGraph p) := by
  classical
  obtain ⟨htree, ⟨f⟩⟩ :=
    (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet C).mp hcat
  let r := C.leafSetᶜ.ncard
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    have hemp : IsEmpty (C.leafSetᶜ : Set W) := by
      refine ⟨fun x ↦ ?_⟩
      have fin0 : Fin r := f x
      rw [h0] at fin0
      exact Fin.elim0 fin0
    have hall_leaf : ∀ w : W, C.IsLeaf w := fun w ↦ by
      by_contra hnl
      exact hemp.false ⟨w, hnl⟩
    obtain ⟨u⟩ := htree.connected.nonempty
    obtain ⟨v, huv, _⟩ := hall_leaf u
    exact not_adj_leaves_of_connected_three_le htree.connected hcard3
      (hall_leaf u) (hall_leaf v) huv
  have hleaf_parent : ∀ x : C.leafSet,
      ∃! s : (C.leafSetᶜ : Set W), C.Adj x.1 s.1 := by
    intro x
    obtain ⟨w, hxw, huniq⟩ := x.2
    have hw_nl : w ∈ C.leafSetᶜ := fun hwl ↦
      not_adj_leaves_of_connected_three_le htree.connected hcard3 x.2 hwl hxw
    exact ⟨⟨w, hw_nl⟩, hxw, fun s hs ↦ Subtype.ext (huniq s.1 hs)⟩
  let parentIdx : C.leafSet → Fin r := fun x ↦ f (hleaf_parent x).choose
  let Fiber : Fin r → Type _ := fun i ↦ {x : C.leafSet // parentIdx x = i}
  let p : Fin r → ℕ := fun i ↦ Nat.card (Fiber i)
  let g : ∀ i : Fin r, Fiber i ≃ Fin (p i) := fun i ↦ Finite.equivFinOfCardEq rfl
  refine ⟨r, hr_pos, p, ⟨{
    toFun := fun w ↦
      if hw : w ∈ C.leafSet then
        .inr ⟨parentIdx ⟨w, hw⟩, g (parentIdx ⟨w, hw⟩) ⟨⟨w, hw⟩, rfl⟩⟩
      else
        .inl (f ⟨w, hw⟩)
    invFun := fun
      | .inl i => (f.symm i).1
      | .inr ⟨i, j⟩ => ((g i).symm j).1.1
    left_inv := fun w ↦ by
      by_cases hw : w ∈ C.leafSet <;> simp [hw]
    right_inv := fun
      | .inl i => by
        have hnot : (f.symm i).1 ∉ C.leafSet := (f.symm i).2
        simp [hnot]
      | .inr ⟨i, j⟩ => by
        obtain ⟨⟨y, hy⟩, hz⟩ : ∃ z : Fiber i, (g i).symm j = z := ⟨(g i).symm j, rfl⟩
        have hgj : g i ⟨y, hy⟩ = j := by rw [← hz, (g i).apply_symm_apply]
        dsimp only
        rw [hz]
        simp only [y.2, ↓reduceDIte]
        change Sum.inr (⟨parentIdx y, g (parentIdx y) ⟨y, rfl⟩⟩ : Σ k, Fin (p k)) =
          Sum.inr ⟨i, j⟩
        subst hy
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hgj))
    map_rel_iff' := fun {a b} ↦ by
      change (caterpillarGraph p).Adj
          (if ha : a ∈ C.leafSet then
            .inr ⟨parentIdx ⟨a, ha⟩, g (parentIdx ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩⟩
          else .inl (f ⟨a, ha⟩))
          (if hb : b ∈ C.leafSet then
            .inr ⟨parentIdx ⟨b, hb⟩, g (parentIdx ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩⟩
          else .inl (f ⟨b, hb⟩)) ↔
        C.Adj a b
      by_cases ha : a ∈ C.leafSet <;> by_cases hb : b ∈ C.leafSet
      · simp only [ha, hb, ↓reduceDIte, caterpillarGraph_adj_inr_inr]
        exact ⟨False.elim, not_adj_leaves_of_connected_three_le htree.connected hcard3 ha hb⟩
      · simp only [ha, hb, ↓reduceDIte, caterpillarGraph_adj_inr_inl]
        obtain ⟨s, has, hs_uniq⟩ := hleaf_parent ⟨a, ha⟩
        have hch : (hleaf_parent ⟨a, ha⟩).choose = s :=
          hs_uniq _ (hleaf_parent ⟨a, ha⟩).choose_spec.1
        have hp_eq : parentIdx ⟨a, ha⟩ = f s := congrArg f hch
        rw [hp_eq, f.injective.eq_iff]
        exact ⟨fun h ↦ by cases h; exact has,
          fun h ↦ (hs_uniq ⟨b, hb⟩ h).symm⟩
      · simp only [ha, hb, ↓reduceDIte, caterpillarGraph_adj_inl_inr]
        obtain ⟨s, hbs, hs_uniq⟩ := hleaf_parent ⟨b, hb⟩
        have hch : (hleaf_parent ⟨b, hb⟩).choose = s :=
          hs_uniq _ (hleaf_parent ⟨b, hb⟩).choose_spec.1
        have hp_eq : parentIdx ⟨b, hb⟩ = f s := congrArg f hch
        rw [hp_eq, f.injective.eq_iff]
        exact ⟨fun h ↦ by cases h; exact hbs.symm,
          fun h ↦ hs_uniq ⟨a, ha⟩ h.symm⟩
      · simp only [ha, hb, ↓reduceDIte, caterpillarGraph_adj_inl_inl]
        exact f.map_adj_iff
  }⟩⟩

/-- For every finite caterpillar `C` (`C.IsCaterpillar`),
`((⊤ : SimpleGraph (Fin 1)).corona C).intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_unit_corona_isCaterpillar_le_two {W : Type*} [Finite W]
    {C : SimpleGraph W} (hcat : C.IsCaterpillar) :
    ((⊤ : SimpleGraph (Fin 1)).corona C).intervalColoringImpropriety ≤ 2 := by
  by_cases hcard3 : 3 ≤ Nat.card W
  · obtain ⟨r, hr, p, ⟨e⟩⟩ := exists_caterpillarGraph_iso hcat hcard3
    rw [(Iso.coronaCongr Iso.refl e).intervalColoringImpropriety_eq]
    exact intervalColoringImpropriety_unit_corona_caterpillarGraph_le_two hr p
  · rw [(coronaFinOneIsoUnitCorona C).intervalColoringImpropriety_eq]
    exact (intervalColoringImpropriety_unitCorona_le_natCard C).trans (by omega)

/-- **Caterpillar Corona Impropriety Theorem**: for any finite simple graph `G` and any finite
caterpillar `C` (`C.IsCaterpillar`),
`(G.corona C).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_le_max_two_of_isCaterpillar
    {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) {C : SimpleGraph W}
    (hcat : C.IsCaterpillar) :
    (G.corona C).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety :=
  (intervalColoringImpropriety_corona_le_max G C).trans
    (max_le_max_right _ (intervalColoringImpropriety_unit_corona_isCaterpillar_le_two hcat))

private def spiderSign (i : Fin 4) : ℤ :=
  if i.val < 2 then 1 else -1

private def spiderFourCoronaColor (legs : Fin 4 → ℕ) :
    Option (Option (Σ i : Fin 4, Fin (legs i))) →
      Option (Option (Σ i : Fin 4, Fin (legs i))) → ℤ
  | none, some none | some none, none => 0
  | none, some (some ⟨i, m⟩) | some (some ⟨i, m⟩), none => spiderSign i * ((m.val : ℤ) + 1)
  | some none, some (some ⟨i, _⟩) | some (some ⟨i, _⟩), some none => spiderSign i
  | some (some ⟨i₁, m₁⟩), some (some ⟨_, m₂⟩) =>
      spiderSign i₁ * ((max m₁.val m₂.val : ℕ) + 1 : ℤ)
  | _, _ => 0

private lemma intervalColoringImpropriety_unitCorona_spiderFour_le_two (legs : Fin 4 → ℕ) :
    (unitCorona (spiderGraph legs)).intervalColoringImpropriety ≤ 2 := by
  let G := unitCorona (spiderGraph legs)
  let Cℤ : G.EdgeLabeling ℤ :=
    EdgeLabeling.mk (fun a b _ ↦ spiderFourCoronaColor legs a b)
      (fun a b hab ↦ by
        rcases a with _ | (_ | ⟨i₁, m₁⟩) <;> rcases b with _ | (_ | ⟨i₂, m₂⟩)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact False.elim hab
        · rfl
        · rfl
        · rfl
        · have hi : i₁ = i₂ := hab.1
          subst hi
          simp [spiderFourCoronaColor, max_comm])
  let B : ℤ := -((max (legs 2) (legs 3) : ℕ) + 1 : ℤ)
  have hB : ∀ ed : G.edgeSet, B ≤ Cℤ ed := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := hs
    change B ≤ Cℤ.get a b hadj
    rcases a with _ | (_ | ⟨i₁, m₁⟩) <;> rcases b with _ | (_ | ⟨i₂, m₂⟩)
    · exact False.elim hadj
    · change B ≤ 0; dsimp [B]; omega
    · change B ≤ spiderSign i₂ * ((m₂.val : ℤ) + 1)
      have hm := m₂.isLt
      fin_cases i₂ <;> dsimp [B, spiderSign] at * <;> omega
    · change B ≤ 0; dsimp [B]; omega
    · exact False.elim hadj
    · change B ≤ spiderSign i₂
      fin_cases i₂ <;> dsimp [B, spiderSign] <;> omega
    · change B ≤ spiderSign i₁ * ((m₁.val : ℤ) + 1)
      have hm := m₁.isLt
      fin_cases i₁ <;> dsimp [B, spiderSign] at * <;> omega
    · change B ≤ spiderSign i₁
      fin_cases i₁ <;> dsimp [B, spiderSign] <;> omega
    · have hi : i₁ = i₂ := hadj.1
      subst hi
      change B ≤ spiderSign i₁ * ((max m₁.val m₂.val : ℕ) + 1 : ℤ)
      have hm1 := m₁.isLt
      have hm2 := m₂.isLt
      fin_cases i₁ <;> dsimp [B, spiderSign] at * <;> omega
  refine intervalColoringImpropriety_le (IsImproperIntervalColoring.of_int Cℤ B hB ?_ ?_)
  · intro x
    rcases x with _ | (_ | ⟨i, m⟩)
    · let lo : ℤ := -(max (legs 2) (legs 3) : ℕ)
      let hi : ℤ := (max (legs 0) (legs 1) : ℕ)
      have hset : Cℤ.incidentColorSet none = Set.Icc lo hi := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_ | (_ | ⟨i, m⟩), hadj, rfl⟩
          · exact False.elim hadj
          · change lo ≤ 0 ∧ 0 ≤ hi
            dsimp [lo, hi]; omega
          · change lo ≤ spiderSign i * ((m.val : ℤ) + 1) ∧
              spiderSign i * ((m.val : ℤ) + 1) ≤ hi
            have hm := m.isLt
            fin_cases i <;> dsimp [lo, hi, spiderSign] at * <;> omega
        · rintro ⟨hclo, hchi⟩
          rcases lt_trichotomy c 0 with hneg | rfl | hpos
          · let d : ℕ := (-c - 1).toNat
            by_cases hd2 : d < legs 2
            · refine ⟨some (some ⟨2, ⟨d, hd2⟩⟩), trivial, ?_⟩
              change (-1 : ℤ) * ((d : ℤ) + 1) = c
              dsimp [d]; omega
            · have hd3 : d < legs 3 := by dsimp [lo, d] at hclo hd2 ⊢; omega
              refine ⟨some (some ⟨3, ⟨d, hd3⟩⟩), trivial, ?_⟩
              change (-1 : ℤ) * ((d : ℤ) + 1) = c
              dsimp [d]; omega
          · exact ⟨some none, trivial, rfl⟩
          · let d : ℕ := (c - 1).toNat
            by_cases hd0 : d < legs 0
            · refine ⟨some (some ⟨0, ⟨d, hd0⟩⟩), trivial, ?_⟩
              change (1 : ℤ) * ((d : ℤ) + 1) = c
              dsimp [d]; omega
            · have hd1 : d < legs 1 := by dsimp [hi, d] at hchi hd0 ⊢; omega
              refine ⟨some (some ⟨1, ⟨d, hd1⟩⟩), trivial, ?_⟩
              change (1 : ℤ) * ((d : ℤ) + 1) = c
              dsimp [d]; omega
      rw [hset]
      exact Set.ordConnected_Icc
    · have h0_mem : (0 : ℤ) ∈ Cℤ.incidentColorSet (some none) := ⟨none, trivial, rfl⟩
      have hsub_pm1 : ∀ c ∈ Cℤ.incidentColorSet (some none), c = -1 ∨ c = 0 ∨ c = 1 := by
        rintro c ⟨_ | (_ | ⟨i, _⟩), hadj, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact False.elim hadj
        · change spiderSign i = -1 ∨ spiderSign i = 0 ∨ spiderSign i = 1
          fin_cases i <;> simp [spiderSign]
      rw [Set.ordConnected_def]
      intro a ha b hb z ⟨hza, hzb⟩
      rcases hsub_pm1 a ha with rfl | rfl | rfl <;>
        rcases hsub_pm1 b hb with rfl | rfl | rfl
      · have hz : z = -1 := by omega
        exact hz ▸ ha
      · rcases (by omega : z = -1 ∨ z = 0) with rfl | rfl
        · exact ha
        · exact h0_mem
      · rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with rfl | rfl | rfl
        · exact ha
        · exact h0_mem
        · exact hb
      · omega
      · have hz : z = 0 := by omega
        exact hz ▸ h0_mem
      · rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
        · exact h0_mem
        · exact hb
      · omega
      · omega
      · have hz : z = 1 := by omega
        exact hz ▸ hb
    · let base : ℤ := spiderSign i * ((m.val : ℤ) + 1)
      have hbase_mem : base ∈ Cℤ.incidentColorSet (some (some ⟨i, m⟩)) :=
        ⟨none, trivial, rfl⟩
      by_cases hnxt : m.val + 1 < legs i
      · let nxt : ℤ := spiderSign i * ((m.val : ℤ) + 2)
        have hstep : nxt = base - 1 ∨ nxt = base ∨ nxt = base + 1 := by
          fin_cases i <;> dsimp [base, nxt, spiderSign] <;> omega
        have hset : Cℤ.incidentColorSet (some (some ⟨i, m⟩)) = insert nxt {base} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨_ | (_ | ⟨i', m'⟩), hadj, rfl⟩
            · exact Or.inr rfl
            · have hm0 : m.val = 0 := hadj
              right
              change spiderSign i = spiderSign i * ((m.val : ℤ) + 1)
              rw [hm0]; simp
            · change spiderSign i * ((max m.val m'.val : ℕ) + 1 : ℤ) = nxt ∨
                spiderSign i * ((max m.val m'.val : ℕ) + 1 : ℤ) = base
              obtain ⟨hii', hstep_m⟩ := hadj
              change i = i' at hii'
              subst hii'
              rcases hstep_m with hm_lt | hm_gt
              · left
                have hmax : max m.val m'.val = m.val + 1 := by dsimp at hm_lt; omega
                rw [hmax]; dsimp [nxt]; ring
              · right
                have hmax : max m.val m'.val = m.val := by dsimp at hm_gt; omega
                rw [hmax]
          · rintro (rfl | rfl)
            · refine ⟨some (some ⟨i, ⟨m.val + 1, hnxt⟩⟩), ⟨rfl, Or.inl rfl⟩, ?_⟩
              change spiderSign i * ((max m.val (m.val + 1) : ℕ) + 1 : ℤ) = nxt
              rw [max_eq_right (Nat.le_succ _)]
              dsimp [nxt]; ring
            · exact hbase_mem
        rw [hset]
        exact ordConnected_insert_of_mem_step
          Set.ordConnected_singleton
          (Set.mem_singleton base) hstep
      · have hset : Cℤ.incidentColorSet (some (some ⟨i, m⟩)) = {base} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_ | (_ | ⟨i', m'⟩), hadj, rfl⟩
            · rfl
            · have hm0 : m.val = 0 := hadj
              change spiderSign i = spiderSign i * ((m.val : ℤ) + 1)
              rw [hm0]; simp
            · change spiderSign i * ((max m.val m'.val : ℕ) + 1 : ℤ) = base
              obtain ⟨hii', hstep_m⟩ := hadj
              change i = i' at hii'
              subst hii'
              have hm' := m'.isLt
              rcases hstep_m with hm_lt | hm_gt
              · dsimp at hm_lt; omega
              · have hmax : max m.val m'.val = m.val := by dsimp at hm_gt; omega
                rw [hmax]
          · intro hc
            exact hc ▸ hbase_mem
        rw [hset]
        exact Set.ordConnected_singleton
  · intro x c
    refine ⟨Cℤ.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    rcases x with _ | (_ | ⟨i, m⟩)
    · rcases lt_trichotomy c 0 with hneg | rfl | hpos
      · let d : ℕ := (-c - 1).toNat
        let a2 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if hd2 : d < legs 2 then some (some ⟨2, ⟨d, hd2⟩⟩) else none
        let a3 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if hd3 : d < legs 3 then some (some ⟨3, ⟨d, hd3⟩⟩) else none
        have hsub : Cℤ.incidentColorNeighbors none c ⊆ {a2, a3} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨_, hc0⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change (0 : ℤ) = c at hc0; omega
          · obtain ⟨_, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i' * ((m'.val : ℤ) + 1) = c at hci
            fin_cases i'
            · dsimp [spiderSign] at hci; omega
            · dsimp [spiderSign] at hci; omega
            · dsimp [spiderSign] at hci
              have hmd : m'.val = d := by dsimp [d]; omega
              have hd2 : d < legs 2 := hmd ▸ m'.isLt
              have hm'_eq : m' = ⟨d, hd2⟩ := Fin.ext hmd
              subst hm'_eq
              left; simp [a2, hd2]
            · dsimp [spiderSign] at hci
              have hmd : m'.val = d := by dsimp [d]; omega
              have hd3 : d < legs 3 := hmd ▸ m'.isLt
              have hm'_eq : m' = ⟨d, hd3⟩ := Fin.ext hmd
              subst hm'_eq
              right; simp [a3, hd3]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      · have hsub : Cℤ.incidentColorNeighbors none 0 ⊆ {some none} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · rfl
          · obtain ⟨_, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i' * ((m'.val : ℤ) + 1) = 0 at hci
            fin_cases i' <;> dsimp [spiderSign] at hci <;> omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · let d : ℕ := (c - 1).toNat
        let a0 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if hd0 : d < legs 0 then some (some ⟨0, ⟨d, hd0⟩⟩) else none
        let a1 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if hd1 : d < legs 1 then some (some ⟨1, ⟨d, hd1⟩⟩) else none
        have hsub : Cℤ.incidentColorNeighbors none c ⊆ {a0, a1} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨_, hc0⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change (0 : ℤ) = c at hc0; omega
          · obtain ⟨_, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i' * ((m'.val : ℤ) + 1) = c at hci
            fin_cases i'
            · dsimp [spiderSign] at hci
              have hmd : m'.val = d := by dsimp [d]; omega
              have hd0 : d < legs 0 := hmd ▸ m'.isLt
              have hm'_eq : m' = ⟨d, hd0⟩ := Fin.ext hmd
              subst hm'_eq
              left; simp [a0, hd0]
            · dsimp [spiderSign] at hci
              have hmd : m'.val = d := by dsimp [d]; omega
              have hd1 : d < legs 1 := hmd ▸ m'.isLt
              have hm'_eq : m' = ⟨d, hd1⟩ := Fin.ext hmd
              subst hm'_eq
              right; simp [a1, hd1]
            · dsimp [spiderSign] at hci; omega
            · dsimp [spiderSign] at hci; omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
    · rcases lt_trichotomy c 0 with hneg | rfl | hpos
      · let b2 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if h2 : 0 < legs 2 then some (some ⟨2, ⟨0, h2⟩⟩) else none
        let b3 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if h3 : 0 < legs 3 then some (some ⟨3, ⟨0, h3⟩⟩) else none
        have hsub : Cℤ.incidentColorNeighbors (some none) c ⊆ {b2, b3} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨_, hc0⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change (0 : ℤ) = c at hc0; omega
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨hadj, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have hm0 : m'.val = 0 := hadj
            change spiderSign i' = c at hci
            fin_cases i'
            · dsimp [spiderSign] at hci; omega
            · dsimp [spiderSign] at hci; omega
            · have h2 : 0 < legs 2 := hm0 ▸ m'.isLt
              have hm'_eq : m' = ⟨0, h2⟩ := Fin.ext hm0
              subst hm'_eq
              left; simp [b2, h2]
            · have h3 : 0 < legs 3 := hm0 ▸ m'.isLt
              have hm'_eq : m' = ⟨0, h3⟩ := Fin.ext hm0
              subst hm'_eq
              right; simp [b3, h3]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      · have hsub : Cℤ.incidentColorNeighbors (some none) 0 ⊆ {none} := by
          rintro (_ | (_ | ⟨i', _⟩)) hz
          · rfl
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨_, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i' = 0 at hci
            fin_cases i' <;> dsimp [spiderSign] at hci <;> omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · let b0 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if h0 : 0 < legs 0 then some (some ⟨0, ⟨0, h0⟩⟩) else none
        let b1 : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
          if h1 : 0 < legs 1 then some (some ⟨1, ⟨0, h1⟩⟩) else none
        have hsub : Cℤ.incidentColorNeighbors (some none) c ⊆ {b0, b1} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨_, hc0⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change (0 : ℤ) = c at hc0; omega
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨hadj, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have hm0 : m'.val = 0 := hadj
            change spiderSign i' = c at hci
            fin_cases i'
            · have h0 : 0 < legs 0 := hm0 ▸ m'.isLt
              have hm'_eq : m' = ⟨0, h0⟩ := Fin.ext hm0
              subst hm'_eq
              left; simp [b0, h0]
            · have h1 : 0 < legs 1 := hm0 ▸ m'.isLt
              have hm'_eq : m' = ⟨0, h1⟩ := Fin.ext hm0
              subst hm'_eq
              right; simp [b1, h1]
            · dsimp [spiderSign] at hci; omega
            · dsimp [spiderSign] at hci; omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
    · let prev : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
        if hm0 : m.val = 0 then some none
        else some (some ⟨i, ⟨m.val - 1, by omega⟩⟩)
      let nxt : Option (Option (Σ i : Fin 4, Fin (legs i))) :=
        if hnxt : m.val + 1 < legs i then some (some ⟨i, ⟨m.val + 1, hnxt⟩⟩) else none
      by_cases hc_base : c = spiderSign i * ((m.val : ℤ) + 1)
      · have hsub : Cℤ.incidentColorNeighbors (some (some ⟨i, m⟩)) c ⊆ {none, prev} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · exact Or.inl rfl
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have hm0 : m.val = 0 := hadj
            right; simp [prev, hm0]
          · obtain ⟨hadj, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i * ((max m.val m'.val : ℕ) + 1 : ℤ) = c at hci
            obtain ⟨hii', hstep⟩ := hadj
            change i = i' at hii'
            subst hii'
            rcases hstep with hm_lt | hm_gt
            · have hmax : max m.val m'.val = m.val + 1 := by dsimp at hm_lt; omega
              rw [hmax, hc_base] at hci
              fin_cases i <;> dsimp [spiderSign] at hci <;> omega
            · dsimp at hm_gt
              have hm_nz : m.val ≠ 0 := by omega
              have hm'_eq : m' = ⟨m.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hm'_eq]
              right; simp [prev, hm_nz]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      · have hsub : Cℤ.incidentColorNeighbors (some (some ⟨i, m⟩)) c ⊆ {nxt} := by
          rintro (_ | (_ | ⟨i', m'⟩)) hz
          · obtain ⟨_, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim (hc_base hci.symm)
          · obtain ⟨hadj, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have hm0 : m.val = 0 := hadj
            change spiderSign i = c at hci
            exact False.elim (hc_base (by rw [hm0, ← hci]; simp))
          · obtain ⟨hadj, hci⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change spiderSign i * ((max m.val m'.val : ℕ) + 1 : ℤ) = c at hci
            obtain ⟨hii', hstep⟩ := hadj
            change i = i' at hii'
            subst hii'
            rcases hstep with hm_lt | hm_gt
            · dsimp at hm_lt
              have hnxt : m.val + 1 < legs i := hm_lt ▸ m'.isLt
              have hm'_eq : m' = ⟨m.val + 1, hnxt⟩ := Fin.ext hm_lt.symm
              rw [hm'_eq]
              simp [nxt, hnxt]
            · have hmax : max m.val m'.val = m.val := by dsimp at hm_gt; omega
              rw [hmax] at hci
              exact False.elim (hc_base hci.symm)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)

private lemma exists_spiderGraph_fin4_iso {ι : Type*} [Finite ι] (legs : ι → ℕ)
    (hcard : Nat.card ι ≤ 4) :
    ∃ legs4 : Fin 4 → ℕ, Nonempty (spiderGraph legs ≃g spiderGraph legs4) := by
  classical
  let e0 : ι ≃ Fin (Nat.card ι) := Finite.equivFinOfCardEq rfl
  let emb : ι ↪ Fin 4 :=
    e0.toEmbedding.trans
      ⟨fun x ↦ ⟨x.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let legs4 : Fin 4 → ℕ := fun j ↦
    if hj : ∃ i : ι, emb i = j then legs hj.choose else 0
  have hlegs_eq : ∀ i : ι, legs4 (emb i) = legs i := fun i ↦ by
    have hex : ∃ i' : ι, emb i' = emb i := ⟨i, rfl⟩
    have hch : hex.choose = i := emb.injective hex.choose_spec
    change (if hj : ∃ i' : ι, emb i' = emb i then legs hj.choose else 0) = legs i
    simp only [hex, ↓reduceDIte, hch]
  let sigEquiv : (Σ i : ι, Fin (legs i)) ≃ (Σ j : Fin 4, Fin (legs4 j)) :=
    { toFun := fun x ↦ ⟨emb x.1, Fin.cast (hlegs_eq x.1).symm x.2⟩
      invFun := fun y ↦
        if hj : ∃ i : ι, emb i = y.1 then
          ⟨hj.choose, Fin.cast (by simp [legs4, hj]) y.2⟩
        else
          Fin.elim0 (Fin.cast (by simp [legs4, hj]) y.2)
      left_inv := fun ⟨i, m⟩ ↦ by
        have hex : ∃ i' : ι, emb i' = emb i := ⟨i, rfl⟩
        have hch : hex.choose = i := emb.injective hex.choose_spec
        dsimp only
        simp only [hex, ↓reduceDIte]
        exact Sigma.ext hch ((Fin.heq_ext_iff (congrArg legs hch)).mpr rfl)
      right_inv := fun ⟨j, m⟩ ↦ by
        by_cases hj : ∃ i : ι, emb i = j
        · have hdite :
              (if h : ∃ i : ι, emb i = j then
                (⟨h.choose, Fin.cast (by simp [legs4, h]) m⟩ : Σ i, Fin (legs i))
              else
                Fin.elim0 (Fin.cast (by simp [legs4, h]) m)) =
              ⟨hj.choose, Fin.cast (by simp [legs4, hj]) m⟩ := by
            simp only [hj, ↓reduceDIte]
          dsimp only
          rw [hdite]
          exact Sigma.ext hj.choose_spec
            ((Fin.heq_ext_iff (congrArg legs4 hj.choose_spec)).mpr rfl)
        · exact Fin.elim0 (Fin.cast (by simp [legs4, hj]) m) }
  refine ⟨legs4, ⟨{
    toEquiv := sigEquiv.optionCongr
    map_rel_iff' := fun {a b} ↦ by
      rcases a with _ | ⟨i₁, m₁⟩ <;> rcases b with _ | ⟨i₂, m₂⟩
      · rfl
      · rfl
      · rfl
      · simp [sigEquiv, emb.injective.eq_iff]
  }⟩⟩

/-- **Universal-Vertex Bound on Spiders (`≤ 4` Legs)**: for any finite leg index type `ι` with
`Nat.card ι ≤ 4` and leg lengths `legs : ι → ℕ`,
`((⊤ : SimpleGraph (Fin 1)).corona (spiderGraph legs)).intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_unit_corona_spiderGraph_le_two
    {ι : Type*} [Finite ι] (legs : ι → ℕ) (hcard : Nat.card ι ≤ 4) :
    ((⊤ : SimpleGraph (Fin 1)).corona (spiderGraph legs)).intervalColoringImpropriety ≤ 2 := by
  obtain ⟨legs4, ⟨iso⟩⟩ := exists_spiderGraph_fin4_iso legs hcard
  rw [(Iso.coronaCongr Iso.refl iso).intervalColoringImpropriety_eq,
    (coronaFinOneIsoUnitCorona (spiderGraph legs4)).intervalColoringImpropriety_eq]
  exact intervalColoringImpropriety_unitCorona_spiderFour_le_two legs4

/-- **Corona Product Corollary for Paths**: for any finite simple graph `G` and `k : ℕ`,
`(G.corona (pathGraph k)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_pathGraph_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (G.corona (pathGraph k)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety :=
  (intervalColoringImpropriety_corona_le_max G (pathGraph k)).trans
    (max_le_max_right _ (intervalColoringImpropriety_unit_corona_pathGraph_le_two k))

/-- **Corona Product Corollary for Cycles**: for any finite simple graph `G` and `k : ℕ`,
`(G.corona (cycleGraph k)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_cycleGraph_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    (G.corona (cycleGraph k)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety :=
  (intervalColoringImpropriety_corona_le_max G (cycleGraph k)).trans
    (max_le_max_right _ (intervalColoringImpropriety_unit_corona_cycleGraph_le_two k))

/-- **Corona Product Corollary for Stars**: for any finite simple graph `G` and finite star graph
`starGraph c`,
`(G.corona (starGraph c)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_starGraph_le {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (c : W) :
    (G.corona (starGraph c)).intervalColoringImpropriety ≤ max 2 G.intervalColoringImpropriety :=
  (intervalColoringImpropriety_corona_le_max G (starGraph c)).trans
    (max_le_max_right _ (intervalColoringImpropriety_unit_corona_starGraph_le_two c))

/-- **Corona Product Corollary for Spiders (`≤ 4` Legs)**: for any finite simple graph `G` and
finite spider graph `spiderGraph legs` with `Nat.card ι ≤ 4`,
`(G.corona (spiderGraph legs)).intervalColoringImpropriety ≤`
`max 2 G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_spiderGraph_le {V ι : Type*} [Finite V] [Finite ι]
    (G : SimpleGraph V) (legs : ι → ℕ) (hcard : Nat.card ι ≤ 4) :
    (G.corona (spiderGraph legs)).intervalColoringImpropriety ≤
      max 2 G.intervalColoringImpropriety :=
  (intervalColoringImpropriety_corona_le_max G (spiderGraph legs)).trans
    (max_le_max_right _ (intervalColoringImpropriety_unit_corona_spiderGraph_le_two legs hcard))

end UniversalAndCaterpillars

end Papers.arxiv_2312_14881
