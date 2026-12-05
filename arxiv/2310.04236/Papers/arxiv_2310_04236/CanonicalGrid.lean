module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.MainTheorems
import Mathlib.Tactic.Linarith

/-!
# Canonical Grid Permutations and Twin-Width Lower Bound

Formalization of Lemma 2 (`lem:canonical-grid-tww`) of Berendsohn, Kozma, and Opler:
the canonical `k × ℓ` grid permutation `σ_{k, ℓ}` has twin-width at least `min k ℓ`, under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-- Grid point `(i, j)` of the canonical `k × ℓ` grid permutation (`i ∈ Fin k`, `j ∈ Fin ℓ`),
having `1`-indexed coordinates `(i * ℓ + (ℓ - 1 - j) + 1, j * k + i + 1)`. -/
def canonicalGridPoint {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) : Point2 :=
  mkPoint2 (((i.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ) + 1) (((j.val * k + i.val : ℕ) : ℝ) + 1)

theorem canonicalGridPoint_def {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    canonicalGridPoint i j =
      mkPoint2 (((i.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ) + 1)
        (((j.val * k + i.val : ℕ) : ℝ) + 1) := rfl

@[simp]
theorem canonicalGridPoint_xCoord {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    xCoord (canonicalGridPoint i j) = ((i.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ) + 1 := rfl

@[simp]
theorem canonicalGridPoint_yCoord {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    yCoord (canonicalGridPoint i j) = ((j.val * k + i.val : ℕ) : ℝ) + 1 := rfl

theorem canonicalGridPoint_mem_permPointSet {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    canonicalGridPoint i j ∈ permPointSet (canonicalGridPerm k ℓ) := by
  refine Finset.mem_image.mpr ⟨finProdFinEquiv (i, j.rev), Finset.mem_univ _, ?_⟩
  apply point2_ext
  · simp only [canonicalGridPoint, xCoord_mkPoint2, finProdFinEquiv, Equiv.coe_fn_mk,
      Fin.val_rev, add_left_inj, Nat.cast_inj]
    have hj : j.val < ℓ := j.isLt
    rw [Nat.mul_comm]
    omega
  · simp only [yCoord_mkPoint2, canonicalGridPoint]
    rw [canonicalGridPerm_apply_prod]

theorem canonicalGridPoint_injective {k ℓ : ℕ} :
    Function.Injective (fun p : Fin k × Fin ℓ ↦ canonicalGridPoint p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hx := congrArg xCoord h
  have hy := congrArg yCoord h
  simp only [canonicalGridPoint, xCoord_mkPoint2, yCoord_mkPoint2, add_left_inj, Nat.cast_inj]
    at hx hy
  have hi₁ : i₁.val < k := i₁.isLt
  have hi₂ : i₂.val < k := i₂.isLt
  have hj₁ : j₁.val < ℓ := j₁.isLt
  have hj₂ : j₂.val < ℓ := j₂.isLt
  have ha₁ : ℓ - 1 - j₁.val < ℓ := by omega
  have ha₂ : ℓ - 1 - j₂.val < ℓ := by omega
  have hi : i₁.val = i₂.val := by nlinarith
  have hj : j₁.val = j₂.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

theorem permPointSet_canonicalGridPerm_eq (k ℓ : ℕ) :
    permPointSet (canonicalGridPerm k ℓ) =
      (Finset.univ : Finset (Fin k × Fin ℓ)).image fun p ↦ canonicalGridPoint p.1 p.2 := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨x, _, rfl⟩
    let p := finProdFinEquiv.symm x
    refine Finset.mem_image.mpr ⟨(p.1, p.2.rev), Finset.mem_univ _, ?_⟩
    have hx_eq : finProdFinEquiv (p.1, p.2.rev.rev) = x := by
      rw [Fin.rev_rev]; exact finProdFinEquiv.apply_symm_apply x
    apply point2_ext
    · simp only [canonicalGridPoint, xCoord_mkPoint2, add_left_inj, Nat.cast_inj]
      have hp2 : p.2.rev.rev.val = ℓ - 1 - p.2.rev.val := by
        rw [Fin.val_rev]; have := p.2.rev.isLt; omega
      have hval := congrArg Fin.val hx_eq
      simp only [finProdFinEquiv, Equiv.coe_fn_mk] at hval
      rw [hp2, Nat.mul_comm, Nat.add_comm] at hval
      exact hval
    · simp only [canonicalGridPoint, yCoord_mkPoint2, add_left_inj, Nat.cast_inj]
      rw [← hx_eq, canonicalGridPerm_apply_prod]
  · rw [Finset.card_image_of_injective _ canonicalGridPoint_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_permPointSet]

/-- Lower bound of **Lemma 2 (`lem:canonical-grid-tww`)**: for `1 ≤ k` and `1 ≤ ℓ`, the
canonical `k × ℓ` grid permutation has twin-width at least `min k ℓ`. -/
theorem min_le_permTwinWidth_canonicalGridPerm {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    min k ℓ ≤ permTwinWidth (canonicalGridPerm k ℓ) := by
  classical
  set P := permPointSet (canonicalGridPerm k ℓ)
  change min k ℓ ≤ pointSetTwinWidth P
  have hPcard : P.card = k * ℓ := card_permPointSet _
  have hPne : P.Nonempty := Finset.card_pos.mp (by rw [hPcard]; exact Nat.mul_pos hk hℓ)
  rcases pointSetTwinWidth_spec hPne with ⟨ms, hwide⟩
  by_cases h1 : min k ℓ = 1
  · rw [h1]
    have h0 : 0 < P.card := hPne.card_pos
    have hmem : AxisRect.singleton (canonicalGridPoint ⟨0, hk⟩ ⟨0, hℓ⟩) ∈ ms.families ⟨0, h0⟩ := by
      rw [ms.init h0]
      exact Finset.mem_image_of_mem _ (canonicalGridPoint_mem_permPointSet _ _)
    have hlt := hwide ⟨0, h0⟩ _ hmem
    change _ < pointSetTwinWidth P at hlt
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  · have hk2 : 2 ≤ k := by omega
    have hℓ2 : 2 ≤ ℓ := by omega
    have hn2 : 2 ≤ P.card := by rw [hPcard]; nlinarith
    have h0 : 0 < P.card := by omega
    have h1lt : 1 < P.card := by omega
    rcases ms.step 0 h1lt with ⟨A, B, hA0, hB0, hAB, hfam1⟩
    rw [ms.init h0] at hA0 hB0 hfam1
    rcases Finset.mem_image.mp hA0 with ⟨p₁, hp₁P, rfl⟩
    rcases Finset.mem_image.mp hB0 with ⟨p₂, hp₂P, rfl⟩
    have hp12 : p₁ ≠ p₂ := fun h ↦ hAB (by rw [h])
    dsimp only [P] at hp₁P hp₂P
    rw [permPointSet_canonicalGridPerm_eq] at hp₁P hp₂P
    rcases Finset.mem_image.mp hp₁P with ⟨⟨i₁, j₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp₂P with ⟨⟨i₂, j₂⟩, _, rfl⟩
    set Q := (AxisRect.singleton (canonicalGridPoint i₁ j₁)).merge
      (AxisRect.singleton (canonicalGridPoint i₂ j₂))
    have hQmem : Q ∈ ms.families ⟨1, h1lt⟩ := by
      rw [hfam1]; exact Finset.mem_insert_self _ _
    have hdeg_lt : (redGraph (ms.families ⟨1, h1lt⟩)).degree ⟨Q, hQmem⟩ <
        pointSetTwinWidth P := hwide ⟨1, h1lt⟩ Q hQmem
    rw [redGraph_degree_eq] at hdeg_lt
    suffices hdeg_ge : min k ℓ - 1 ≤
        ((ms.families ⟨1, h1lt⟩).filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S).card by
      change _ < pointSetTwinWidth P at hdeg_lt
      omega
    have hp_ne_prod : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hp12 (by cases h; rfl)
    by_cases hcaseX : (i₁.val < i₂.val ∧ j₂.val ≤ j₁.val) ∨ (i₂.val < i₁.val ∧ j₁.val ≤ j₂.val)
    · have hex : ∃ ia ib ja jb,
          ((ia = i₁ ∧ ja = j₁ ∧ ib = i₂ ∧ jb = j₂) ∨ (ia = i₂ ∧ ja = j₂ ∧ ib = i₁ ∧ jb = j₁)) ∧
          ia.val < ib.val ∧ jb.val ≤ ja.val := by
        rcases hcaseX with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact ⟨i₁, i₂, j₁, j₂, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hi, hj⟩
        · exact ⟨i₂, i₁, j₂, j₁, Or.inr ⟨rfl, rfl, rfl, rfl⟩, hi, hj⟩
      rcases hex with ⟨ia, ib, ja, jb, hpair, hia_lt, hjb_le⟩
      have hQ_eq : Q = (AxisRect.singleton (canonicalGridPoint ia ja)).merge
          (AxisRect.singleton (canonicalGridPoint ib jb)) := by
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rfl
        · simp [Q, AxisRect.merge_def, min_comm, max_comm]
      let witnessPt : Fin ℓ → Point2 := fun j ↦
        if j.val < ja.val then canonicalGridPoint ia j else canonicalGridPoint ib j
      have hwit_ne : ∀ j : Fin ℓ, j ≠ ja →
          witnessPt j ≠ canonicalGridPoint i₁ j₁ ∧
          witnessPt j ≠ canonicalGridPoint i₂ j₂ := by
        intro j hj
        have hjne : j.val ≠ ja.val := Fin.val_ne_of_ne hj
        have h1 : witnessPt j ≠ canonicalGridPoint ia ja := by
          dsimp only [witnessPt]; split_ifs with hlt
          · exact fun h ↦ hj (Prod.mk.inj (canonicalGridPoint_injective h)).2
          · exact fun h ↦ (Nat.ne_of_lt hia_lt).symm
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).1)
        have h2 : witnessPt j ≠ canonicalGridPoint ib jb := by
          dsimp only [witnessPt]; split_ifs with hlt
          · exact fun h ↦ (Nat.ne_of_lt hia_lt)
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).1)
          · have hjb_lt : jb.val < j.val := by omega
            exact fun h ↦ (Nat.ne_of_lt hjb_lt).symm
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).2)
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      have hwit_in_fam : ∀ j : Fin ℓ, j ≠ ja →
          AxisRect.singleton (witnessPt j) ∈ ms.families ⟨1, h1lt⟩ := by
        intro j hj
        rw [hfam1]
        refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩)
        · refine Finset.mem_image_of_mem _ ?_
          dsimp only [witnessPt]
          split_ifs <;> exact canonicalGridPoint_mem_permPointSet _ _
        · simp only [Finset.mem_singleton, AxisRect.singleton_inj]
          exact (hwit_ne j hj).1
        · simp only [Finset.mem_singleton, AxisRect.singleton_inj]
          exact (hwit_ne j hj).2
      have hwit_neQ : ∀ j : Fin ℓ, j ≠ ja → AxisRect.singleton (witnessPt j) ≠ Q := by
        intro j _ hEq
        have hw_zero : (AxisRect.singleton (witnessPt j)).width = 0 := by
          simp [AxisRect.width_def]
        have hQ_pos : 0 < Q.width := by
          rw [hQ_eq]
          simp only [AxisRect.width_def, AxisRect.merge_xMin, AxisRect.merge_xMax,
            AxisRect.singleton_xMin, AxisRect.singleton_xMax, canonicalGridPoint, xCoord_mkPoint2]
          have hlt_nat : (ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) < ib.val * ℓ + (ℓ - 1 - jb.val) := by
            have : (ia.val + 1) * ℓ ≤ ib.val * ℓ := Nat.mul_le_mul_right ℓ hia_lt
            have : ℓ - 1 - ja.val < ℓ := by omega
            nlinarith
          have hcast : (((ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) : ℝ) + 1) <
              (((ib.val * ℓ + (ℓ - 1 - jb.val) : ℕ) : ℝ) + 1) := by
            have hcast0 : (((ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) : ℝ)) <
                (((ib.val * ℓ + (ℓ - 1 - jb.val) : ℕ) : ℝ)) := by exact_mod_cast hlt_nat
            linarith
          rw [min_eq_left (le_of_lt hcast), max_eq_right (le_of_lt hcast)]
          linarith
        rw [hEq] at hw_zero
        linarith
      have hwit_nhom : ∀ j : Fin ℓ, j ≠ ja →
          ¬ Q.IsHomogeneous (AxisRect.singleton (witnessPt j)) := by
        intro j hj hhom
        have hjne : j.val ≠ ja.val := Fin.val_ne_of_ne hj
        rcases hhom with ⟨hx_disj, _⟩
        rw [hQ_eq] at hx_disj
        simp only [AxisRect.merge_xMin, AxisRect.merge_xMax,
          AxisRect.singleton_xMin, AxisRect.singleton_xMax] at hx_disj
        have hx_lo : xCoord (canonicalGridPoint ia ja) ≤ xCoord (witnessPt j) := by
          dsimp only [witnessPt]; split_ifs with hlt
          · have hnat : (ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) ≤ ia.val * ℓ + (ℓ - 1 - j.val) := by
              have : ℓ - 1 - ja.val ≤ ℓ - 1 - j.val := by omega
              nlinarith
            simp only [canonicalGridPoint, xCoord_mkPoint2]
            have hcast0 : (((ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) : ℝ)) ≤
                (((ia.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
          · have hnat : (ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) ≤ ib.val * ℓ + (ℓ - 1 - j.val) := by
              have : (ia.val + 1) * ℓ ≤ ib.val * ℓ := Nat.mul_le_mul_right ℓ hia_lt
              have : ℓ - 1 - ja.val < ℓ := by omega
              nlinarith
            simp only [canonicalGridPoint, xCoord_mkPoint2]
            have hcast0 : (((ia.val * ℓ + (ℓ - 1 - ja.val) : ℕ) : ℝ)) ≤
                (((ib.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
        have hx_hi : xCoord (witnessPt j) ≤ xCoord (canonicalGridPoint ib jb) := by
          dsimp only [witnessPt]; split_ifs with hlt
          · have hnat : (ia.val * ℓ + (ℓ - 1 - j.val) : ℕ) ≤ ib.val * ℓ + (ℓ - 1 - jb.val) := by
              have : (ia.val + 1) * ℓ ≤ ib.val * ℓ := Nat.mul_le_mul_right ℓ hia_lt
              have : ℓ - 1 - j.val < ℓ := by omega
              nlinarith
            simp only [canonicalGridPoint, xCoord_mkPoint2]
            have hcast0 : (((ia.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ)) ≤
                (((ib.val * ℓ + (ℓ - 1 - jb.val) : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
          · have hnat : (ib.val * ℓ + (ℓ - 1 - j.val) : ℕ) ≤ ib.val * ℓ + (ℓ - 1 - jb.val) := by
              have : ℓ - 1 - j.val ≤ ℓ - 1 - jb.val := by omega
              nlinarith
            simp only [canonicalGridPoint, xCoord_mkPoint2]
            have hcast0 : (((ib.val * ℓ + (ℓ - 1 - j.val) : ℕ) : ℝ)) ≤
                (((ib.val * ℓ + (ℓ - 1 - jb.val) : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
        rcases hx_disj with h | h <;> linarith [hx_hi, hx_lo,
          le_max_right (xCoord (canonicalGridPoint ia ja)) (xCoord (canonicalGridPoint ib jb)),
          min_le_left (xCoord (canonicalGridPoint ia ja)) (xCoord (canonicalGridPoint ib jb))]
      calc min k ℓ - 1
        _ ≤ ℓ - 1 := Nat.sub_le_sub_right (min_le_right k ℓ) 1
        _ = (Finset.univ.erase ja).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ja), Finset.card_univ, Fintype.card_fin]
        _ ≤ ((ms.families ⟨1, h1lt⟩).filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S).card := by
            refine Finset.card_le_card_of_injOn
              (fun j ↦ AxisRect.singleton (witnessPt j)) ?_ ?_
            · intro j hj
              have hjne := (Finset.mem_erase.mp hj).1
              exact Finset.mem_filter.mpr
                ⟨hwit_in_fam j hjne, hwit_neQ j hjne, hwit_nhom j hjne⟩
            · intro a _ b _ heq
              have hpt := AxisRect.singleton_inj.mp heq
              dsimp only [witnessPt] at hpt
              split_ifs at hpt
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).2
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).2
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).2
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).2
    · have hcaseY : (i₁.val ≤ i₂.val ∧ j₁.val < j₂.val) ∨ (i₂.val ≤ i₁.val ∧ j₂.val < j₁.val) := by
        by_cases hi12 : i₁.val < i₂.val
        · have hj12 : j₁.val < j₂.val := by
            by_contra hle; exact hcaseX (Or.inl ⟨hi12, by omega⟩)
          exact Or.inl ⟨by omega, hj12⟩
        · by_cases hi21 : i₂.val < i₁.val
          · have hj21 : j₂.val < j₁.val := by
              by_contra hle; exact hcaseX (Or.inr ⟨hi21, by omega⟩)
            exact Or.inr ⟨by omega, hj21⟩
          · have hieq : i₁ = i₂ := Fin.ext (by omega)
            have hjne : j₁.val ≠ j₂.val := fun h ↦ hp_ne_prod (Prod.ext hieq (Fin.ext h))
            rcases lt_or_gt_of_ne hjne with hj12 | hj21
            · exact Or.inl ⟨by omega, hj12⟩
            · exact Or.inr ⟨by omega, hj21⟩
      have hex : ∃ ia ib ja jb,
          ((ia = i₁ ∧ ja = j₁ ∧ ib = i₂ ∧ jb = j₂) ∨ (ia = i₂ ∧ ja = j₂ ∧ ib = i₁ ∧ jb = j₁)) ∧
          ia.val ≤ ib.val ∧ ja.val < jb.val := by
        rcases hcaseY with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact ⟨i₁, i₂, j₁, j₂, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hi, hj⟩
        · exact ⟨i₂, i₁, j₂, j₁, Or.inr ⟨rfl, rfl, rfl, rfl⟩, hi, hj⟩
      rcases hex with ⟨ia, ib, ja, jb, hpair, hia_le, hja_lt⟩
      have hQ_eq : Q = (AxisRect.singleton (canonicalGridPoint ia ja)).merge
          (AxisRect.singleton (canonicalGridPoint ib jb)) := by
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rfl
        · simp [Q, AxisRect.merge_def, min_comm, max_comm]
      let witnessPt : Fin k → Point2 := fun i ↦
        if ia.val < i.val then canonicalGridPoint i ja else canonicalGridPoint i jb
      have hwit_ne : ∀ i : Fin k, i ≠ ia →
          witnessPt i ≠ canonicalGridPoint i₁ j₁ ∧
          witnessPt i ≠ canonicalGridPoint i₂ j₂ := by
        intro i hi
        have hine : i.val ≠ ia.val := Fin.val_ne_of_ne hi
        have h1 : witnessPt i ≠ canonicalGridPoint ia ja := by
          dsimp only [witnessPt]; split_ifs with hlt
          · exact fun h ↦ hi (Prod.mk.inj (canonicalGridPoint_injective h)).1
          · exact fun h ↦ (Nat.ne_of_lt hja_lt).symm
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).2)
        have h2 : witnessPt i ≠ canonicalGridPoint ib jb := by
          dsimp only [witnessPt]; split_ifs with hlt
          · exact fun h ↦ (Nat.ne_of_lt hja_lt)
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).2)
          · have hib_gt : i.val < ib.val := by omega
            exact fun h ↦ (Nat.ne_of_lt hib_gt)
              (congrArg Fin.val (Prod.mk.inj (canonicalGridPoint_injective h)).1)
        rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      have hwit_in_fam : ∀ i : Fin k, i ≠ ia →
          AxisRect.singleton (witnessPt i) ∈ ms.families ⟨1, h1lt⟩ := by
        intro i hi
        rw [hfam1]
        refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩)
        · refine Finset.mem_image_of_mem _ ?_
          dsimp only [witnessPt]
          split_ifs <;> exact canonicalGridPoint_mem_permPointSet _ _
        · simp only [Finset.mem_singleton, AxisRect.singleton_inj]
          exact (hwit_ne i hi).1
        · simp only [Finset.mem_singleton, AxisRect.singleton_inj]
          exact (hwit_ne i hi).2
      have hwit_neQ : ∀ i : Fin k, i ≠ ia → AxisRect.singleton (witnessPt i) ≠ Q := by
        intro i _ hEq
        have hw_zero : (AxisRect.singleton (witnessPt i)).height = 0 := by
          simp [AxisRect.height_def]
        have hQ_pos : 0 < Q.height := by
          rw [hQ_eq]
          simp only [AxisRect.height_def, AxisRect.merge_yMin, AxisRect.merge_yMax,
            AxisRect.singleton_yMin, AxisRect.singleton_yMax, canonicalGridPoint, yCoord_mkPoint2]
          have hlt_nat : (ja.val * k + ia.val : ℕ) < jb.val * k + ib.val := by
            have : (ja.val + 1) * k ≤ jb.val * k := Nat.mul_le_mul_right k hja_lt
            nlinarith [ia.isLt, ib.isLt]
          have hcast : (((ja.val * k + ia.val : ℕ) : ℝ) + 1) <
              (((jb.val * k + ib.val : ℕ) : ℝ) + 1) := by
            have hcast0 : (((ja.val * k + ia.val : ℕ) : ℝ)) <
                (((jb.val * k + ib.val : ℕ) : ℝ)) := by exact_mod_cast hlt_nat
            linarith
          rw [min_eq_left (le_of_lt hcast), max_eq_right (le_of_lt hcast)]
          linarith
        rw [hEq] at hw_zero
        linarith
      have hwit_nhom : ∀ i : Fin k, i ≠ ia →
          ¬ Q.IsHomogeneous (AxisRect.singleton (witnessPt i)) := by
        intro i hi hhom
        have hine : i.val ≠ ia.val := Fin.val_ne_of_ne hi
        rcases hhom with ⟨_, hy_disj⟩
        rw [hQ_eq] at hy_disj
        simp only [AxisRect.merge_yMin, AxisRect.merge_yMax,
          AxisRect.singleton_yMin, AxisRect.singleton_yMax] at hy_disj
        have hy_lo : yCoord (canonicalGridPoint ia ja) ≤ yCoord (witnessPt i) := by
          dsimp only [witnessPt]; split_ifs with hlt
          · have hnat : (ja.val * k + ia.val : ℕ) ≤ ja.val * k + i.val := by omega
            simp only [canonicalGridPoint, yCoord_mkPoint2]
            have hcast0 : (((ja.val * k + ia.val : ℕ) : ℝ)) ≤
                (((ja.val * k + i.val : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
          · have hnat : (ja.val * k + ia.val : ℕ) ≤ jb.val * k + i.val := by
              have : (ja.val + 1) * k ≤ jb.val * k := Nat.mul_le_mul_right k hja_lt
              nlinarith [ia.isLt]
            simp only [canonicalGridPoint, yCoord_mkPoint2]
            have hcast0 : (((ja.val * k + ia.val : ℕ) : ℝ)) ≤
                (((jb.val * k + i.val : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
        have hy_hi : yCoord (witnessPt i) ≤ yCoord (canonicalGridPoint ib jb) := by
          dsimp only [witnessPt]; split_ifs with hlt
          · have hnat : (ja.val * k + i.val : ℕ) ≤ jb.val * k + ib.val := by
              have : (ja.val + 1) * k ≤ jb.val * k := Nat.mul_le_mul_right k hja_lt
              nlinarith [i.isLt]
            simp only [canonicalGridPoint, yCoord_mkPoint2]
            have hcast0 : (((ja.val * k + i.val : ℕ) : ℝ)) ≤
                (((jb.val * k + ib.val : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
          · have hnat : (jb.val * k + i.val : ℕ) ≤ jb.val * k + ib.val := by omega
            simp only [canonicalGridPoint, yCoord_mkPoint2]
            have hcast0 : (((jb.val * k + i.val : ℕ) : ℝ)) ≤
                (((jb.val * k + ib.val : ℕ) : ℝ)) := by exact_mod_cast hnat
            linarith
        rcases hy_disj with h | h <;> linarith [hy_hi, hy_lo,
          le_max_right (yCoord (canonicalGridPoint ia ja)) (yCoord (canonicalGridPoint ib jb)),
          min_le_left (yCoord (canonicalGridPoint ia ja)) (yCoord (canonicalGridPoint ib jb))]
      calc min k ℓ - 1
        _ ≤ k - 1 := Nat.sub_le_sub_right (min_le_left k ℓ) 1
        _ = (Finset.univ.erase ia).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ia), Finset.card_univ, Fintype.card_fin]
        _ ≤ ((ms.families ⟨1, h1lt⟩).filter fun S ↦ S ≠ Q ∧ ¬ Q.IsHomogeneous S).card := by
            refine Finset.card_le_card_of_injOn
              (fun i ↦ AxisRect.singleton (witnessPt i)) ?_ ?_
            · intro i hi
              have hine := (Finset.mem_erase.mp hi).1
              exact Finset.mem_filter.mpr
                ⟨hwit_in_fam i hine, hwit_neQ i hine, hwit_nhom i hine⟩
            · intro a _ b _ heq
              have hpt := AxisRect.singleton_inj.mp heq
              dsimp only [witnessPt] at hpt
              split_ifs at hpt
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).1
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).1
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).1
              · exact (Prod.mk.inj (canonicalGridPoint_injective hpt)).1

end Papers.arxiv_2310_04236
