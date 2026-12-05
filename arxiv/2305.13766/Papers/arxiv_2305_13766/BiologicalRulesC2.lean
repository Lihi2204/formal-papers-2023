module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.Canalization
public import Papers.arxiv_2305_13766.VanHamPreservation

import Mathlib.Tactic

/-!
# Appendix Table `tab:MVrulesC2` Biological Rules (`arXiv:2305.13766`)

Formalizes all 6 multivalued biological regulatory rules from Appendix Table `tab:MVrulesC2` of
Remy–Ruet (`arXiv:2305.13766`), together with the Boolean-regulator variant of `Der`
(`derBinRegsRule`). For every rule, all four canalization statuses are proved in Lean under standard
Lean axioms: multivalued nested canalization (`IsMixedNC`), soft nested canalization
(`IsSoftlyNestedCanalizingFun`), weak nested canalization (`IsWeaklyNestedCanalizingFun`), and
nested canalization of both threshold components of its Van Ham Booleanization
(`BooleanFunction.IsPartialNestedCanalizing` on `admissibleSet`).

## Main declarations

- **Situation (d) rules in `tab:MVrulesC2`**:
  `mRosRule`, `cRosRule`, `cNadphNadpRule`, `derRule`, `spi1Rule` (not WNC, not SNC, not NC, and
  not Booleanized NC).
- **Boolean-regulator variant of `Der`**:
  `derBinRegsRule` (`Aos` and `Kek` Boolean, Situation (c): not WNC, Booleanized NC).
- **Situation (c) discrepancy in `tab:MVrulesC2`**:
  `e2f1Rule` (compiled `E2F1` rule in `tab:MVrulesC2`: not WNC, yet both threshold components of
  its Van Ham Booleanization are partial NC).

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{tab:MVrulesC2}` (and `\label{tab:MVnodesD}`):
  `mRosRule`, `cRosRule`, `cNadphNadpRule`, `derRule`, `e2f1Rule`, `spi1Rule`.

## Formalization Notes

1. In Table `\label{tab:MVnodesD}` and Table `\label{tab:MVrulesC2}`, `E2F1` is classified in
   Situation (d) (not WNC, non-NC Booleanization). However, for the compiled rule in Table
   `\label{tab:MVrulesC2}`, both Booleanized threshold components simplify unconditionally to nested
   canalizing functions (`E2F1 ≥ 1 ↔ ¬RB1 ∧ ¬RBL2 ∧ (RAS ∨ E2F3 ≥ 1)` and
   `E2F1 ≥ 2 ↔ ¬RB1 ∧ ¬RBL2 ∧ ATM:2 ∧ CHEK:2 ∧ (RAS ∨ E2F3:2)`), placing `e2f1Rule` in
   Situation (c) (`isPartialNestedCanalizing_booleanize_e2f1Rule`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766.BioRule

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Private Helpers -/

section Helpers

private abbrev vhC2 {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (j : ℕ)
    (hj : j < k i - 1 := by decide) : VanHamIndex k := ⟨i, ⟨j, hj⟩⟩

private lemma pair_subset_intRangeC2 {m : ℕ} (u v : Fin m) :
    ({(u.1 : ℤ), (v.1 : ℤ)} : Finset ℤ) ⊆ intRange m := fun _ hz ↦ by
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact mem_intRange_iff.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_singleton.mp h]; exact mem_intRange_iff.mpr ⟨by omega, by omega⟩

private lemma not_isWeaklyNestedCanalizing_of_subbox2C2 {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (i₀ i₁ : Fin n) (h01 : i₀ ≠ i₁)
    (a₀ a₁ : Fin (k i₀)) (ha : a₀ ≠ a₁) (b₀ b₁ : Fin (k i₁)) (hb : b₀ ≠ b₁)
    (base : (i : Fin n) → Fin (k i))
    (h00_01 : f (Function.update (Function.update base i₀ a₀) i₁ b₀) ≠
      f (Function.update (Function.update base i₀ a₀) i₁ b₁))
    (h10_11 : f (Function.update (Function.update base i₀ a₁) i₁ b₀) ≠
      f (Function.update (Function.update base i₀ a₁) i₁ b₁))
    (h00_10 : f (Function.update (Function.update base i₀ a₀) i₁ b₀) ≠
      f (Function.update (Function.update base i₀ a₁) i₁ b₀))
    (h01_11 : f (Function.update (Function.update base i₀ a₀) i₁ b₁) ≠
      f (Function.update (Function.update base i₀ a₁) i₁ b₁)) :
    ¬ IsWeaklyNestedCanalizingFun f := by
  classical
  rw [isWeaklyNestedCanalizingFun_def]; intro hwnc
  let pt : Fin (k i₀) → Fin (k i₁) → (i : Fin n) → Fin (k i) := fun x y ↦
    Function.update (Function.update base i₀ x) i₁ y
  let Ω' : Fin n → Finset ℤ := fun i ↦
    if i = i₀ then {(a₀.1 : ℤ), (a₁.1 : ℤ)} else if i = i₁ then {(b₀.1 : ℤ), (b₁.1 : ℤ)}
    else {((base i).1 : ℤ)}
  have hsub : ∀ i : Fin n, Ω' i ⊆ intRange (k i) := fun i ↦ by
    dsimp only [Ω']; split_ifs with hi0 hi1
    · exact hi0 ▸ pair_subset_intRangeC2 a₀ a₁
    · exact hi1 ▸ pair_subset_intRangeC2 b₀ b₁
    · exact Finset.singleton_subset_iff.mpr (mem_intRange_iff.mpr ⟨by omega, by omega⟩)
  have hne : ∀ i : Fin n, (Ω' i).Nonempty := fun i ↦ by dsimp only [Ω']; split_ifs <;> simp
  have hcard : 1 < Fintype.card (Domain Ω') := by
    refine (one_lt_card_domain_iff Ω' hne).mpr ⟨i₀, ?_⟩
    have h0 : Ω' i₀ = {(a₀.1 : ℤ), (a₁.1 : ℤ)} := by simp [Ω']
    rw [h0, Finset.card_insert_of_notMem]; · simp
    · simp only [Finset.mem_singleton]; intro h; apply ha; ext; omega
  cases hwnc.restrict_subset hsub hne with
  | base _ _ _ hc => omega
  | step _ _ _ _ i hi v hv val hcan _ =>
      let liftPt (x : Fin (k i₀)) (y : Fin (k i₁))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁) : Domain Ω' := fun j ↦
        if hj0 : j = i₀ then ⟨(x.1 : ℤ), hj0 ▸ hx⟩
        else if hj1 : j = i₁ then ⟨(y.1 : ℤ), hj1 ▸ hy⟩
        else ⟨((base j).1 : ℤ), by dsimp only [Ω']; simp [hj0, hj1]⟩
      have heval : ∀ (x : Fin (k i₀)) (y : Fin (k i₁))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁),
          subsetFun hsub (liftFun f) (liftPt x y hx hy) = f (pt x y) := fun x y hx hy ↦ by
        simp only [subsetFun_apply, liftFun_apply]; congr 1; funext j; apply Fin.ext
        apply Nat.cast_injective (R := ℤ); rw [coe_finEquivIntRange_symm, subsetIncl_apply_coe]
        dsimp only [liftPt, pt]
        by_cases hj0 : j = i₀; · subst hj0; simp [h01]
        by_cases hj1 : j = i₁; · subst hj1; simp [hj0]
        simp [hj0, hj1]
      have hpair : ∀ {x x' : Fin (k i₀)} {y y' : Fin (k i₁)}
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hx' : (x'.1 : ℤ) ∈ Ω' i₀)
          (hy : (y.1 : ℤ) ∈ Ω' i₁) (hy' : (y'.1 : ℤ) ∈ Ω' i₁),
          (liftPt x y hx hy i).1 = v → (liftPt x' y' hx' hy' i).1 = v →
          f (pt x y) = f (pt x' y') := fun hx hx' hy hy' h1 h2 ↦
        (heval _ _ hx hy).symm.trans
          ((hcan _ h1).trans ((hcan _ h2).symm.trans (heval _ _ hx' hy')))
      have ha0 : (a₀.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have ha1 : (a₁.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have hb0 : (b₀.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      have hb1 : (b₁.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      by_cases hi0 : i = i₀
      · subst hi0; simp only [Ω', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact h00_01 (hpair ha0 ha0 hb0 hb1 (by simp [liftPt]) (by simp [liftPt]))
        · exact h10_11 (hpair ha1 ha1 hb0 hb1 (by simp [liftPt]) (by simp [liftPt]))
      · by_cases hi1 : i = i₁
        · subst hi1; simp only [Ω', hi0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact h00_10 (hpair ha0 ha1 hb0 hb0 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
          · exact h01_11 (hpair ha0 ha1 hb1 hb1 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
        · have hcard1 : Ω' i = {((base i).1 : ℤ)} := by simp [Ω', hi0, hi1]
          rw [hcard1, Finset.card_singleton] at hi; omega

private lemma not_isWeaklyNestedCanalizing_of_orSwitchC2 {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (a₀ a₁ : Fin (k i₀)) (ha : a₀ ≠ a₁) (b₀ b₁ : Fin (k i₁)) (c₀ c₁ : Fin (k i₂))
    (base : (i : Fin n) → Fin (k i))
    (h000_010 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₁) i₂ c₀))
    (h000_001 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₁))
    (h100_110 : f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₀) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₁) i₂ c₀))
    (h010_110 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₁) i₂ c₀) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₁) i₂ c₀))
    (h001_101 : f (Function.update (Function.update (Function.update base i₀ a₀) i₁ b₀) i₂ c₁) ≠
      f (Function.update (Function.update (Function.update base i₀ a₁) i₁ b₀) i₂ c₁)) :
    ¬ IsWeaklyNestedCanalizingFun f := by
  classical
  rw [isWeaklyNestedCanalizingFun_def]; intro hwnc
  let pt : Fin (k i₀) → Fin (k i₁) → Fin (k i₂) → (i : Fin n) → Fin (k i) := fun x y z ↦
    Function.update (Function.update (Function.update base i₀ x) i₁ y) i₂ z
  let Ω' : Fin n → Finset ℤ := fun i ↦
    if i = i₀ then {(a₀.1 : ℤ), (a₁.1 : ℤ)} else if i = i₁ then {(b₀.1 : ℤ), (b₁.1 : ℤ)}
    else if i = i₂ then {(c₀.1 : ℤ), (c₁.1 : ℤ)} else {((base i).1 : ℤ)}
  have hsub : ∀ i : Fin n, Ω' i ⊆ intRange (k i) := fun i ↦ by
    dsimp only [Ω']; split_ifs with hi0 hi1 hi2
    · exact hi0 ▸ pair_subset_intRangeC2 a₀ a₁
    · exact hi1 ▸ pair_subset_intRangeC2 b₀ b₁
    · exact hi2 ▸ pair_subset_intRangeC2 c₀ c₁
    · exact Finset.singleton_subset_iff.mpr (mem_intRange_iff.mpr ⟨by omega, by omega⟩)
  have hne : ∀ i : Fin n, (Ω' i).Nonempty := fun i ↦ by dsimp only [Ω']; split_ifs <;> simp
  have hcard : 1 < Fintype.card (Domain Ω') := by
    refine (one_lt_card_domain_iff Ω' hne).mpr ⟨i₀, ?_⟩
    have h0 : Ω' i₀ = {(a₀.1 : ℤ), (a₁.1 : ℤ)} := by simp [Ω']
    rw [h0, Finset.card_insert_of_notMem]; · simp
    · simp only [Finset.mem_singleton]; intro h; apply ha; ext; omega
  cases hwnc.restrict_subset hsub hne with
  | base _ _ _ hc => omega
  | step _ _ _ _ i hi v hv val hcan _ =>
      let liftPt (x : Fin (k i₀)) (y : Fin (k i₁)) (z : Fin (k i₂))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁) (hz : (z.1 : ℤ) ∈ Ω' i₂) :
          Domain Ω' := fun j ↦
        if hj0 : j = i₀ then ⟨(x.1 : ℤ), hj0 ▸ hx⟩
        else if hj1 : j = i₁ then ⟨(y.1 : ℤ), hj1 ▸ hy⟩
        else if hj2 : j = i₂ then ⟨(z.1 : ℤ), hj2 ▸ hz⟩
        else ⟨((base j).1 : ℤ), by dsimp only [Ω']; simp [hj0, hj1, hj2]⟩
      have heval : ∀ (x : Fin (k i₀)) (y : Fin (k i₁)) (z : Fin (k i₂))
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hy : (y.1 : ℤ) ∈ Ω' i₁) (hz : (z.1 : ℤ) ∈ Ω' i₂),
          subsetFun hsub (liftFun f) (liftPt x y z hx hy hz) = f (pt x y z) :=
        fun x y z hx hy hz ↦ by
          simp only [subsetFun_apply, liftFun_apply]; congr 1; funext j; apply Fin.ext
          apply Nat.cast_injective (R := ℤ); rw [coe_finEquivIntRange_symm, subsetIncl_apply_coe]
          dsimp only [liftPt, pt]
          by_cases hj0 : j = i₀; · subst hj0; simp [h01, h02]
          by_cases hj1 : j = i₁; · subst hj1; simp [hj0, h12]
          by_cases hj2 : j = i₂; · subst hj2; simp [hj0, hj1]
          simp [hj0, hj1, hj2]
      have hpair : ∀ {x x' : Fin (k i₀)} {y y' : Fin (k i₁)} {z z' : Fin (k i₂)}
          (hx : (x.1 : ℤ) ∈ Ω' i₀) (hx' : (x'.1 : ℤ) ∈ Ω' i₀)
          (hy : (y.1 : ℤ) ∈ Ω' i₁) (hy' : (y'.1 : ℤ) ∈ Ω' i₁)
          (hz : (z.1 : ℤ) ∈ Ω' i₂) (hz' : (z'.1 : ℤ) ∈ Ω' i₂),
          (liftPt x y z hx hy hz i).1 = v → (liftPt x' y' z' hx' hy' hz' i).1 = v →
          f (pt x y z) = f (pt x' y' z') := fun hx hx' hy hy' hz hz' h1 h2 ↦
        (heval _ _ _ hx hy hz).symm.trans
          ((hcan _ h1).trans ((hcan _ h2).symm.trans (heval _ _ _ hx' hy' hz')))
      have ha0 : (a₀.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have ha1 : (a₁.1 : ℤ) ∈ Ω' i₀ := by simp [Ω']
      have hb0 : (b₀.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      have hb1 : (b₁.1 : ℤ) ∈ Ω' i₁ := by simp [Ω', h01.symm]
      have hc0 : (c₀.1 : ℤ) ∈ Ω' i₂ := by simp [Ω', h02.symm, h12.symm]
      have hc1 : (c₁.1 : ℤ) ∈ Ω' i₂ := by simp [Ω', h02.symm, h12.symm]
      by_cases hi0 : i = i₀
      · subst hi0; simp only [Ω', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact h000_010 (hpair ha0 ha0 hb0 hb1 hc0 hc0 (by simp [liftPt]) (by simp [liftPt]))
        · exact h100_110 (hpair ha1 ha1 hb0 hb1 hc0 hc0 (by simp [liftPt]) (by simp [liftPt]))
      · by_cases hi1 : i = i₁
        · subst hi1; simp only [Ω', hi0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact h000_001
              (hpair ha0 ha0 hb0 hb0 hc0 hc1 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
          · exact h010_110
              (hpair ha0 ha1 hb1 hb1 hc0 hc0 (by simp [liftPt, hi0]) (by simp [liftPt, hi0]))
        · by_cases hi2 : i = i₂
          · subst hi2
            simp only [Ω', hi0, hi1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact h000_010 (hpair ha0 ha0 hb0 hb1 hc0 hc0
                (by simp [liftPt, hi0, hi1]) (by simp [liftPt, hi0, hi1]))
            · exact h001_101 (hpair ha0 ha1 hb0 hb0 hc1 hc1
                (by simp [liftPt, hi0, hi1]) (by simp [liftPt, hi0, hi1]))
          · have hcard1 : Ω' i = {((base i).1 : ℤ)} := by simp [Ω', hi0, hi1, hi2]
            rw [hcard1, Finset.card_singleton] at hi; omega

private lemma not_isPartialNestedCanalizing_of_blocked_subboxC2 {n m : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3} (c : Fin 2)
    (pts : Fin m → (i : Fin n) → Fin (k i)) (J : Finset (VanHamIndex k))
    (hdiff : ∃ j₁ j₂ : Fin m,
      decide (c.1 + 1 ≤ (f (pts j₁)).1) ≠ decide (c.1 + 1 ≤ (f (pts j₂)).1))
    (hconst : ∀ ia : VanHamIndex k, ia ∉ J →
      ∃ v : Bool, ∀ j : Fin m, decide (ia.2.1 + 1 ≤ (pts j ia.1).1) = v)
    (hblock : ∀ ia ∈ J, ∀ v : Bool, ∃ j₁ j₂ : Fin m,
      decide (ia.2.1 + 1 ≤ (pts j₁ ia.1).1) = v ∧
      decide (ia.2.1 + 1 ≤ (pts j₂ ia.1).1) = v ∧
      decide (c.1 + 1 ≤ (f (pts j₁)).1) ≠ decide (c.1 + 1 ≤ (f (pts j₂)).1)) :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
      (booleanizeFun hk f a)) := by
  simp only [← vanHamBit_def, ← vanHamMap_apply] at hconst hblock
  classical
  intro hall
  have hc := hall c
  rw [BooleanFunction.isPartialNestedCanalizing_iff] at hc
  rcases hc with ⟨σ, a, b, hwith⟩
  rw [BooleanFunction.isPartialNestedCanalizingWith_iff] at hwith
  let S : Finset (Fin (Fintype.card (VanHamIndex k))) := Finset.univ.filter (fun r ↦ σ r ∈ J)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnoJ : ∀ ia : VanHamIndex k, ia ∉ J := fun ia hia ↦ by
      have hmem : σ.symm ia ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hia⟩
      rw [hne] at hmem; exact Finset.notMem_empty _ hmem
    rcases hdiff with ⟨j₁, j₂, hne⟩
    have hmap : vanHamMap k (pts j₁) = vanHamMap k (pts j₂) := funext fun ia ↦ by
      obtain ⟨v, hv⟩ := hconst ia (hnoJ ia)
      exact (hv j₁).trans (hv j₂).symm
    exact hne (by rw [vanHamMap_injective k hmap])
  let r₀ := S.min' hS
  have hr₀ : σ r₀ ∈ J := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hnot_in : ∀ j < r₀, σ j ∉ J := fun j hj hJ ↦
    not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)) hj
  have hprev : ∀ j < r₀, ∀ l : Fin m, vanHamMap k (pts l) (σ j) ≠ a j := by
    suffices h : ∀ t : ℕ, ∀ j : Fin (Fintype.card (VanHamIndex k)),
        j.1 = t → j < r₀ → ∀ l : Fin m, vanHamMap k (pts l) (σ j) ≠ a j from
      fun j hj l ↦ h j.1 j rfl hj l
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro j hjt hjr l heq
      obtain ⟨v, hv⟩ := hconst (σ j) (hnot_in j hjr)
      have hva : v = a j := (hv l).symm.trans heq
      rcases hdiff with ⟨j₁, j₂, hne⟩
      have hp : ∀ q : Fin m, ∀ r < j, vanHamMap k (pts q) (σ r) ≠ a r := fun q r hrj ↦
        ih r.1 (hjt ▸ Fin.lt_def.mp hrj) r rfl (lt_trans hrj hjr) q
      have e1 := hwith j ⟨vanHamMap k (pts j₁), vanHamMap_mem_admissibleSet k (pts j₁)⟩ (hp j₁)
        ((hv j₁).trans hva)
      have e2 := hwith j ⟨vanHamMap k (pts j₂), vanHamMap_mem_admissibleSet k (pts j₂)⟩ (hp j₂)
        ((hv j₂).trans hva)
      simp only [booleanizeFun_apply, vanHamInv_vanHamMap] at e1 e2
      exact hne (e1.trans e2.symm)
  obtain ⟨j₁, j₂, h1, h2, hne⟩ := hblock (σ r₀) hr₀ (a r₀)
  have e1 := hwith r₀ ⟨vanHamMap k (pts j₁), vanHamMap_mem_admissibleSet k (pts j₁)⟩
    (fun j hj ↦ hprev j hj j₁) h1
  have e2 := hwith r₀ ⟨vanHamMap k (pts j₂), vanHamMap_mem_admissibleSet k (pts j₂)⟩
    (fun j hj ↦ hprev j hj j₂) h2
  simp only [booleanizeFun_apply, vanHamInv_vanHamMap] at e1 e2
  exact hne (e1.trans e2.symm)

private lemma vanHamInv_bit_ltC2 {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (y : admissibleSet k) (i : Fin n) (j : Fin (k i - 1)) :
    y.1 ⟨i, j⟩ = true ↔ j.1 < (vanHamInv k hk y.1 i).1 := by
  have hy := vanHamMap_vanHamInv k hk y.1 y.2
  conv_lhs => rw [← hy, vanHamMap_apply]
  rw [vanHamBit_eq_true_iff, Nat.lt_iff_add_one_le]

private lemma vanHamInv_bit_leC2 {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (y : admissibleSet k) (i : Fin n) (j : Fin (k i - 1)) :
    y.1 ⟨i, j⟩ = false ↔ (vanHamInv k hk y.1 i).1 ≤ j.1 := by
  have hy := vanHamMap_vanHamInv k hk y.1 y.2
  conv_lhs => rw [← hy, vanHamMap_apply]
  exact vanHamBit_eq_false_iff k (vanHamInv k hk y.1) ⟨i, j⟩

private lemma isPartialNestedCanalizing_booleanize_conjDisjC2 {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) (f : ((i : Fin n) → Fin (k i)) → Fin 3) (c : Fin 2)
    (K : ℕ) (hK : K = vanHamLen k) (ord : Fin K → VanHamIndex k)
    (hord : Function.Injective ord) (nConj nDisj : ℕ) (a : Fin K → Bool)
    (hspec : ∀ x : (i : Fin n) → Fin (k i), decide (c.1 + 1 ≤ (f x).1) =
      (decide (∀ j : Fin K, j.1 < nConj →
        if a j then (x (ord j).1).1 ≤ (ord j).2.1 else (ord j).2.1 < (x (ord j).1).1) &&
       decide (∃ j : Fin K, nConj ≤ j.1 ∧ j.1 < nConj + nDisj ∧
        if a j then (ord j).2.1 < (x (ord j).1).1 else (x (ord j).1).1 ≤ (ord j).2.1))) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f c) := by
  rw [BooleanFunction.isPartialNestedCanalizing_iff]
  have hcard : Fintype.card (VanHamIndex k) = K := (card_vanHamIndex k).trans hK.symm
  let e : Fin (Fintype.card (VanHamIndex k)) ≃ Fin K := finCongr hcard
  let σ₀ : Fin K ≃ VanHamIndex k := Equiv.ofBijective ord ((Fintype.bijective_iff_injective_and_card
    ord).mpr ⟨hord, (Fintype.card_fin K).trans hcard.symm⟩)
  let b : Fin K → Bool := fun r ↦ decide (nConj ≤ r.1 ∧ r.1 < nConj + nDisj)
  refine ⟨e.trans σ₀, a ∘ e, b ∘ e, ?_⟩
  rw [BooleanFunction.isPartialNestedCanalizingWith_iff]
  intro r y hprev hcur; rw [booleanizeFun_apply, hspec (vanHamInv k hk y.1)]
  have hbit : ∀ (j : Fin K) (v : Bool), y.1 (ord j) = !v →
      if v then (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1
      else (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1 := fun j v hv ↦ by
    cases v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    · exact (vanHamInv_bit_ltC2 hk y (ord j).1 (ord j).2).mp hv
    · exact (vanHamInv_bit_leC2 hk y (ord j).1 (ord j).2).mp hv
  have hprev' : ∀ j : Fin K, j < e r → if a j then (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1
      else (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1 := fun j hj ↦ hbit j (a j) <| by
    have hj' := hprev (e.symm j) (by simpa [e, Fin.lt_def] using hj)
    simp only [e, σ₀, Equiv.trans_apply, Equiv.ofBijective_apply, Function.comp_apply] at hj'
    cases hv : y.1 (ord j) <;> cases ha : a j <;> simp_all
  have hcur' : if a (e r) then (ord (e r)).2.1 < (vanHamInv k hk y.1 (ord (e r)).1).1
      else (vanHamInv k hk y.1 (ord (e r)).1).1 ≤ (ord (e r)).2.1 := by
    have hc := hbit (e r) (!(a (e r))) (by
      simp only [Bool.not_not]; simpa [σ₀, Equiv.trans_apply, Equiv.ofBijective_apply] using hcur)
    cases ha : a (e r) <;> simpa [ha] using hc
  change _ = b (e r); dsimp only [b]
  by_cases hr1 : (e r).1 < nConj
  · have hfalse : ¬ (∀ j : Fin K, j.1 < nConj →
        if a j then (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1
        else (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1) := fun hall ↦ by
      have h := hall (e r) hr1
      cases ha : a (e r) <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at h hcur' <;> omega
    rw [decide_eq_false hfalse, Bool.false_and, decide_eq_false (by omega)]
  · have hconj : ∀ j : Fin K, j.1 < nConj →
        if a j then (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1
        else (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1 := fun j hj ↦
      hprev' j (Fin.lt_def.mpr (by omega))
    rw [decide_eq_true hconj, Bool.true_and]
    by_cases hr2 : (e r).1 < nConj + nDisj
    · have hex : ∃ j : Fin K, nConj ≤ j.1 ∧ j.1 < nConj + nDisj ∧
          if a j then (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1
          else (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1 :=
        ⟨e r, Nat.le_of_not_lt hr1, hr2, hcur'⟩
      rw [decide_eq_true hex, decide_eq_true ⟨Nat.le_of_not_lt hr1, hr2⟩]
    · have hnoex : ¬ ∃ j : Fin K, nConj ≤ j.1 ∧ j.1 < nConj + nDisj ∧
          if a j then (ord j).2.1 < (vanHamInv k hk y.1 (ord j).1).1
          else (vanHamInv k hk y.1 (ord j).1).1 ≤ (ord j).2.1 := by
        rintro ⟨j, _, hj2, hjc⟩
        have hp := hprev' j (Fin.lt_def.mpr (by omega))
        cases ha : a j <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hp hjc <;> omega
      rw [decide_eq_false hnoex, decide_eq_false (by omega)]

private lemma isPartialNestedCanalizing_booleanize_of_finSeqC2 {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) (f : ((i : Fin n) → Fin (k i)) → Fin 3) (c : Fin 2)
    (K : ℕ) (hK : K = vanHamLen k) (ord : Fin K → VanHamIndex k)
    (hord : Function.Injective ord) (a b : Fin K → Bool)
    (hspec : ∀ (r : Fin K) (x : (i : Fin n) → Fin (k i)),
      (∀ j < r, vanHamMap k x (ord j) ≠ a j) → vanHamMap k x (ord r) = a r →
      decide (c.1 + 1 ≤ (f x).1) = b r) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f c) := by
  rw [BooleanFunction.isPartialNestedCanalizing_iff]
  have hcard : Fintype.card (VanHamIndex k) = K := (card_vanHamIndex k).trans hK.symm
  let e : Fin (Fintype.card (VanHamIndex k)) ≃ Fin K := finCongr hcard
  let σ₀ : Fin K ≃ VanHamIndex k := Equiv.ofBijective ord ((Fintype.bijective_iff_injective_and_card
    ord).mpr ⟨hord, (Fintype.card_fin K).trans hcard.symm⟩)
  refine ⟨e.trans σ₀, a ∘ e, b ∘ e, ?_⟩
  rw [BooleanFunction.isPartialNestedCanalizingWith_iff]
  intro r y hprev hcur
  rw [booleanizeFun_apply]
  let x := vanHamInv k hk y.1
  have hy : y.1 = vanHamMap k x := (vanHamMap_vanHamInv k hk y.1 y.2).symm
  refine hspec (e r) x (fun j hj ↦ ?_) ?_
  · have hp := hprev (e.symm j) (by simpa [e, Fin.lt_def] using hj)
    simpa [hy, e, σ₀] using hp
  · simpa [hy, e, σ₀] using hcur

end Helpers

/-! ### Table `tab:MVrulesC2` Rules -/

section TableC2

/-- Arity vector `[2, 3, 2, 3, 3, 3]` for `mROS` (`mPRX`, `mGPX`, `ETC`, `mGR`, `mTR`, `cROS`). -/
abbrev mRosArities : Fin 6 → ℕ := ![2, 3, 2, 3, 3, 3]
lemma mRosArities_pos : ∀ i, 0 < mRosArities i := by decide
/-- Multivalued rule for `mROS` (`tab:MVrulesC2`). -/
def mRosRule (x : (i : Fin 6) → Fin (mRosArities i)) : Fin 3 :=
  if (((x 0).1 = 0 ∧ 1 ≤ (x 1).1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0)) ∧
      ((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1) ∧ (x 5).1 = 0 then 1
  else if (((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧
        ¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1)) ∨
      (1 ≤ (x 5).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨
        1 ≤ (x 4).1)) then 2 else 0
/-- Definitional unfolding of `mRosRule`. -/
lemma mRosRule_def (x : (i : Fin 6) → Fin (mRosArities i)) :
    mRosRule x = if (((x 0).1 = 0 ∧ 1 ≤ (x 1).1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0)) ∧
        ((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1) ∧ (x 5).1 = 0 then 1
      else if (((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧
          ¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1)) ∨
        (1 ≤ (x 5).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨
          1 ≤ (x 4).1)) then 2 else 0 := rfl
@[simp, grind =] lemma mRosRule_apply (x : (i : Fin 6) → Fin (mRosArities i)) :
    mRosRule x = if (((x 0).1 = 0 ∧ 1 ≤ (x 1).1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0)) ∧
        ((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1) ∧ (x 5).1 = 0 then 1
      else if (((x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧
          ¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1)) ∨
        (1 ≤ (x 5).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ 1 ≤ (x 3).1 ∨
          1 ≤ (x 4).1)) then 2 else 0 := rfl
/-- `mRosRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_mRosRule : ¬ IsWeaklyNestedCanalizingFun mRosRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 4 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `mRosRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_mRosRule : ¬ IsSoftlyNestedCanalizingFun mRosRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_mRosRule h.isWeaklyNestedCanalizingFun
/-- `mRosRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mRosRule : ¬ IsMixedNC (Nat.zero_lt_succ 5) mRosRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_mRosRule (isSoftlyNestedCanalizing_of_isMixedNC h)

private def mRosPt (a b c d : ℕ) (ha : a < 2 := by decide) (hb : b < 3 := by decide)
    (hc : c < 2 := by decide) (hd : d < 3 := by decide) :
    (i : Fin 6) → Fin (mRosArities i)
  | 0 => ⟨a, ha⟩
  | 1 => ⟨b, hb⟩
  | 2 => ⟨c, hc⟩
  | 3 => ⟨d, hd⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨0, by decide⟩

private def mRosPts : Fin 8 → (i : Fin 6) → Fin (mRosArities i)
  | 0 => mRosPt 0 0 0 0
  | 1 => mRosPt 0 0 0 1
  | 2 => mRosPt 0 1 1 0
  | 3 => mRosPt 1 0 1 0
  | 4 => mRosPt 1 1 0 0
  | 5 => mRosPt 1 1 1 1
  | 6 => mRosPt 0 1 0 0
  | 7 => mRosPt 1 0 0 1

/-- Not all threshold components of the Van Ham Booleanization of `mRosRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_mRosRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mRosArities)
      (booleanizeFun mRosArities_pos mRosRule a)) :=
  not_isPartialNestedCanalizing_of_blocked_subboxC2 mRosArities_pos 0 mRosPts
    {vhC2 0 0, vhC2 1 0, vhC2 2 0, vhC2 3 0}
    (by decide) (by decide) (by decide)

/-- Arity vector `[2, 3, 2, 2, 3, 3, 3]` for `cROS`
(`cPRX`, `cGPX`, `NOX2`, `DUOX1`, `cTR`, `cGR`, `mROS`). -/
abbrev cRosArities : Fin 7 → ℕ := ![2, 3, 2, 2, 3, 3, 3]
lemma cRosArities_pos : ∀ i, 0 < cRosArities i := by decide
/-- Multivalued rule for `cROS` (`tab:MVrulesC2`). -/
def cRosRule (x : (i : Fin 7) → Fin (cRosArities i)) : Fin 3 :=
  if (((x 0).1 = 1 ∧ (x 1).1 = 0) ∨ ((x 0).1 = 0 ∧ 1 ≤ (x 1).1)) ∧
      ((x 2).1 = 1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧ (x 6).1 = 0 then 1
  else if (¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1) ∧
        ((x 2).1 = 1 ∨ 1 ≤ (x 6).1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) ∨
      (1 ≤ (x 6).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ (x 3).1 = 1 ∨
        1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) then 2 else 0
/-- Definitional unfolding of `cRosRule`. -/
lemma cRosRule_def (x : (i : Fin 7) → Fin (cRosArities i)) :
    cRosRule x = if (((x 0).1 = 1 ∧ (x 1).1 = 0) ∨ ((x 0).1 = 0 ∧ 1 ≤ (x 1).1)) ∧
        ((x 2).1 = 1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧ (x 6).1 = 0 then 1
      else if (¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1) ∧
          ((x 2).1 = 1 ∨ 1 ≤ (x 6).1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) ∨
        (1 ≤ (x 6).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ (x 3).1 = 1 ∨
          1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) then 2 else 0 := rfl
@[simp, grind =] lemma cRosRule_apply (x : (i : Fin 7) → Fin (cRosArities i)) :
    cRosRule x = if (((x 0).1 = 1 ∧ (x 1).1 = 0) ∨ ((x 0).1 = 0 ∧ 1 ≤ (x 1).1)) ∧
        ((x 2).1 = 1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1) ∧ (x 6).1 = 0 then 1
      else if (¬ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1) ∧
          ((x 2).1 = 1 ∨ 1 ≤ (x 6).1 ∨ (x 3).1 = 1 ∨ 1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) ∨
        (1 ≤ (x 6).1 ∧ ((x 0).1 = 1 ∨ 1 ≤ (x 1).1 ∨ (x 2).1 = 1 ∨ (x 3).1 = 1 ∨
          1 ≤ (x 4).1 ∨ 1 ≤ (x 5).1)) then 2 else 0 := rfl
/-- `cRosRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_cRosRule : ¬ IsWeaklyNestedCanalizingFun cRosRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 5 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `cRosRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_cRosRule : ¬ IsSoftlyNestedCanalizingFun cRosRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_cRosRule h.isWeaklyNestedCanalizingFun
/-- `cRosRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cRosRule : ¬ IsMixedNC (Nat.zero_lt_succ 6) cRosRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_cRosRule (isSoftlyNestedCanalizing_of_isMixedNC h)

private def cRosPt (a b c d : ℕ) (ha : a < 2 := by decide) (hb : b < 3 := by decide)
    (hc : c < 2 := by decide) (hd : d < 2 := by decide) :
    (i : Fin 7) → Fin (cRosArities i)
  | 0 => ⟨a, ha⟩
  | 1 => ⟨b, hb⟩
  | 2 => ⟨c, hc⟩
  | 3 => ⟨d, hd⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨0, by decide⟩

private def cRosPts : Fin 8 → (i : Fin 7) → Fin (cRosArities i)
  | 0 => cRosPt 0 0 0 0
  | 1 => cRosPt 0 0 0 1
  | 2 => cRosPt 0 1 1 0
  | 3 => cRosPt 1 0 1 0
  | 4 => cRosPt 1 1 0 0
  | 5 => cRosPt 1 1 1 1
  | 6 => cRosPt 0 1 0 0
  | 7 => cRosPt 1 0 0 1

/-- Not all threshold components of the Van Ham Booleanization of `cRosRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_cRosRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cRosArities)
      (booleanizeFun cRosArities_pos cRosRule a)) :=
  not_isPartialNestedCanalizing_of_blocked_subboxC2 cRosArities_pos 0 cRosPts
    {vhC2 0 0, vhC2 1 0, vhC2 2 0, vhC2 3 0}
    (by decide) (by decide) (by decide)

/-- Arity vector `[2, 2, 2]` for `cNADPH_NADP` (`mShuttle`, `PPP`, `GLUTAMINOLYSIS`). -/
abbrev cNadphNadpArities : Fin 3 → ℕ := ![2, 2, 2]
lemma cNadphNadpArities_pos : ∀ i, 0 < cNadphNadpArities i := by decide
/-- Multivalued rule for `cNADPH_NADP` (`tab:MVrulesC2`). -/
def cNadphNadpRule (x : (i : Fin 3) → Fin (cNadphNadpArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) then 1
  else if ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
      ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) ∨
      ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) then 2 else 0
/-- Definitional unfolding of `cNadphNadpRule`. -/
lemma cNadphNadpRule_def (x : (i : Fin 3) → Fin (cNadphNadpArities i)) :
    cNadphNadpRule x = if ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) then 1
      else if ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) then 2 else 0 := rfl
@[simp, grind =] lemma cNadphNadpRule_apply (x : (i : Fin 3) → Fin (cNadphNadpArities i)) :
    cNadphNadpRule x = if ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) then 1
      else if ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) then 2 else 0 := rfl
/-- `cNadphNadpRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_cNadphNadpRule :
    ¬ IsWeaklyNestedCanalizingFun cNadphNadpRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, cNadphNadpArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `cNadphNadpRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_cNadphNadpRule :
    ¬ IsSoftlyNestedCanalizingFun cNadphNadpRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_cNadphNadpRule h.isWeaklyNestedCanalizingFun
/-- `cNadphNadpRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cNadphNadpRule : ¬ IsMixedNC (Nat.zero_lt_succ 2) cNadphNadpRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_cNadphNadpRule (isSoftlyNestedCanalizing_of_isMixedNC h)

private def cnPt (a b c : ℕ) (ha : a < 2 := by decide) (hb : b < 2 := by decide)
    (hc : c < 2 := by decide) : (i : Fin 3) → Fin (cNadphNadpArities i)
  | 0 => ⟨a, ha⟩
  | 1 => ⟨b, hb⟩
  | 2 => ⟨c, hc⟩

private def cnPts : Fin 8 → (i : Fin 3) → Fin (cNadphNadpArities i)
  | 0 => cnPt 0 0 0
  | 1 => cnPt 0 0 1
  | 2 => cnPt 0 1 0
  | 3 => cnPt 0 1 1
  | 4 => cnPt 1 0 0
  | 5 => cnPt 1 0 1
  | 6 => cnPt 1 1 0
  | 7 => cnPt 1 1 1

/-- Not all threshold components of the Van Ham Booleanization of `cNadphNadpRule` are partial NC:
threshold `a = 1` (`cNADPH_NADP ≥ 2`) is the 2-of-3 majority function on `{0, 1}^3`. -/
theorem not_isPartialNestedCanalizing_booleanize_cNadphNadpRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cNadphNadpArities)
      (booleanizeFun cNadphNadpArities_pos cNadphNadpRule a)) :=
  not_isPartialNestedCanalizing_of_blocked_subboxC2 cNadphNadpArities_pos 1 cnPts
    {vhC2 0 0, vhC2 1 0, vhC2 2 0}
    (by decide) (by decide) (by decide)

/-- Arity vector `[3, 2, 3, 3, 2, 2]` for `Der` (`Spi`, `Vein`, `Aos`, `Kek`, `Cbl`, `Shc`) with
ternary `Aos` and `Kek`. -/
abbrev derArities : Fin 6 → ℕ := ![3, 2, 3, 3, 2, 2]
lemma derArities_pos : ∀ i, 0 < derArities i := by decide
/-- Multivalued rule for `Der` (`tab:MVrulesC2`) with ternary `Aos` and `Kek`:
`1: ((Spi:1 ∨ Vein) ∧ ¬Aos:1 ∧ ¬Kek:1 ∧ ¬Cbl ∧ ¬Spi:2 ∧ Shc) ∨
(Spi:2 ∧ Shc ∧ (Kek:1 ∨ Aos:1 ∨ Cbl))`,
`2: Spi:2 ∧ ¬Kek:1 ∧ ¬Aos:1 ∧ ¬Cbl ∧ Shc`. -/
def derRule (x : (i : Fin 6) → Fin (derArities i)) : Fin 3 :=
  if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧ (x 4).1 = 0 ∧
        (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
      ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
  else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2 else 0
/-- Definitional unfolding of `derRule`. -/
lemma derRule_def (x : (i : Fin 6) → Fin (derArities i)) :
    derRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧ (x 4).1 = 0 ∧
          (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
        ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2
      else 0 := rfl
@[simp, grind =] lemma derRule_apply (x : (i : Fin 6) → Fin (derArities i)) :
    derRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧ (x 4).1 = 0 ∧
          (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
        ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2
      else 0 := rfl
/-- `derRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_derRule : ¬ IsWeaklyNestedCanalizingFun derRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 2 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 5 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `derRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_derRule : ¬ IsSoftlyNestedCanalizingFun derRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_derRule h.isWeaklyNestedCanalizingFun
/-- `derRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_derRule : ¬ IsMixedNC (Nat.zero_lt_succ 5) derRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_derRule (isSoftlyNestedCanalizing_of_isMixedNC h)

private def derPt (s v a k : ℕ) (hs : s < 3 := by decide) (hv : v < 2 := by decide)
    (ha : a < 3 := by decide) (hk : k < 3 := by decide) :
    (i : Fin 6) → Fin (derArities i)
  | 0 => ⟨s, hs⟩
  | 1 => ⟨v, hv⟩
  | 2 => ⟨a, ha⟩
  | 3 => ⟨k, hk⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩

private def derPts : Fin 9 → (i : Fin 6) → Fin (derArities i)
  | 0 => derPt 0 1 0 0
  | 1 => derPt 0 1 0 1
  | 2 => derPt 0 1 0 2
  | 3 => derPt 0 1 1 0
  | 4 => derPt 0 1 1 1
  | 5 => derPt 0 1 1 2
  | 6 => derPt 0 1 2 0
  | 7 => derPt 0 1 2 1
  | 8 => derPt 0 1 2 2

/-- Not all threshold components of the Van Ham Booleanization of `derRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_derRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet derArities)
      (booleanizeFun derArities_pos derRule a)) :=
  not_isPartialNestedCanalizing_of_blocked_subboxC2 derArities_pos 0 derPts
    {vhC2 2 0, vhC2 2 1, vhC2 3 0, vhC2 3 1}
    (by decide) (by decide) (by decide)

/-- Arity vector `[3, 2, 2, 2, 2, 2]` for `derBinRegsRule` (`Aos` and `Kek` Boolean). -/
abbrev derBinRegsArities : Fin 6 → ℕ := ![3, 2, 2, 2, 2, 2]
lemma derBinRegsArities_pos : ∀ i, 0 < derBinRegsArities i := by decide
/-- Boolean-regulator variant of `Der` (`Aos` and `Kek` of arity `2`). -/
def derBinRegsRule (x : (i : Fin 6) → Fin (derBinRegsArities i)) : Fin 3 :=
  if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧ (x 4).1 = 0 ∧
        (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
      ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
  else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2 else 0
/-- Definitional unfolding of `derBinRegsRule`. -/
lemma derBinRegsRule_def (x : (i : Fin 6) → Fin (derBinRegsArities i)) :
    derBinRegsRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧
          (x 4).1 = 0 ∧ (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
        ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2
      else 0 := rfl
@[simp, grind =] lemma derBinRegsRule_apply (x : (i : Fin 6) → Fin (derBinRegsArities i)) :
    derBinRegsRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 ≠ 1 ∧ (x 3).1 ≠ 1 ∧
          (x 4).1 = 0 ∧ (x 0).1 ≠ 2 ∧ (x 5).1 = 1) ∨
        ((x 0).1 = 2 ∧ (x 5).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 2).1 = 1 ∨ (x 4).1 = 1)) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 ≠ 1 ∧ (x 2).1 ≠ 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 then 2
      else 0 := rfl
/-- `derBinRegsRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_derBinRegsRule :
    ¬ IsWeaklyNestedCanalizingFun derBinRegsRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 2 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 5 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `derBinRegsRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_derBinRegsRule :
    ¬ IsSoftlyNestedCanalizingFun derBinRegsRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_derBinRegsRule h.isWeaklyNestedCanalizingFun
/-- `derBinRegsRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_derBinRegsRule : ¬ IsMixedNC (Nat.zero_lt_succ 5) derBinRegsRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_derBinRegsRule (isSoftlyNestedCanalizing_of_isMixedNC h)

private lemma derBinRegs_ge1_iff (x : (i : Fin 6) → Fin (derBinRegsArities i)) :
    1 ≤ (derBinRegsRule x).1 ↔
      (x 5).1 = 1 ∧ ((x 0).1 = 2 ∨
        ((x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ ((x 0).1 = 1 ∨ (x 1).1 = 1))) := by
  have hx0 : (x 0).1 < 3 := (x 0).2; have hx1 : (x 1).1 < 2 := (x 1).2
  have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 2 := (x 3).2
  have hx4 : (x 4).1 < 2 := (x 4).2; have hx5 : (x 5).1 < 2 := (x 5).2
  dsimp only [derBinRegsRule]
  split_ifs with h1 h2
  · simp only [Fin.val_one, le_refl, true_iff]
    rcases h1 with ⟨h01, ha, hk, hc, _, h5⟩ | ⟨h02, h5, hor⟩
    · exact ⟨h5, Or.inr ⟨by omega, by omega, hc, h01⟩⟩
    · exact ⟨h5, Or.inl h02⟩
  · simp only [Fin.val_two, Nat.one_le_ofNat, true_iff]
    exact ⟨h2.2.2.2.2, Or.inl h2.1⟩
  · simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, false_iff, not_and, not_or]
    intro h5
    refine ⟨fun h02 ↦ h2 ⟨h02, fun hk ↦ h1 (Or.inr ⟨h02, h5, Or.inl hk⟩),
      fun ha ↦ h1 (Or.inr ⟨h02, h5, Or.inr (Or.inl ha)⟩), ?_, h5⟩, ?_⟩
    · by_contra hc; exact h1 (Or.inr ⟨h02, h5, Or.inr (Or.inr (by omega))⟩)
    · intro ha hk hc
      refine ⟨fun h0 ↦ h1 (Or.inl ⟨Or.inl h0, by omega, by omega, hc, fun h02 ↦
        h2 ⟨h02, by omega, by omega, hc, h5⟩, h5⟩),
        fun h1' ↦ h1 (Or.inl ⟨Or.inr h1', by omega, by omega, hc, fun h02 ↦
        h2 ⟨h02, by omega, by omega, hc, h5⟩, h5⟩)⟩

private lemma derBinRegs_ge2_iff (x : (i : Fin 6) → Fin (derBinRegsArities i)) :
    2 ≤ (derBinRegsRule x).1 ↔
      (x 0).1 = 2 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ (x 5).1 = 1 := by
  have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 2 := (x 3).2
  have hx4 : (x 4).1 < 2 := (x 4).2
  dsimp only [derBinRegsRule]
  split_ifs with h1 h2
  · simp only [Fin.val_one, Nat.not_ofNat_le_one, false_iff, not_and]
    intro h02 ha hk hc h5
    rcases h1 with ⟨_, _, _, _, hne, _⟩ | ⟨_, _, hor⟩
    · exact hne h02
    · omega
  · simp only [Fin.val_two, le_refl, true_iff]
    exact ⟨h2.1, by omega, by omega, h2.2.2.2.1, h2.2.2.2.2⟩
  · simp only [Fin.val_zero, Nat.not_le_of_lt (by decide : 0 < 2), false_iff, not_and]
    intro h02 ha hk hc h5
    exact h2 ⟨h02, by omega, by omega, hc, h5⟩

private def der0Ord : Fin 7 → VanHamIndex derBinRegsArities
  | 0 => vhC2 5 0 | 1 => vhC2 0 1 | 2 => vhC2 2 0 | 3 => vhC2 3 0
  | 4 => vhC2 4 0 | 5 => vhC2 0 0 | 6 => vhC2 1 0

private def der0A : Fin 7 → Bool
  | 0 => false | 1 => true | 2 => true | 3 => true | 4 => true | 5 => true | 6 => false

private def der0B : Fin 7 → Bool
  | 0 => false | 1 => true | 2 => false | 3 => false | 4 => false | 5 => true | 6 => false

private def der1Ord : Fin 7 → VanHamIndex derBinRegsArities
  | 0 => vhC2 0 0 | 1 => vhC2 0 1 | 2 => vhC2 2 0 | 3 => vhC2 3 0
  | 4 => vhC2 4 0 | 5 => vhC2 5 0 | 6 => vhC2 1 0

private def der1A : Fin 7 → Bool
  | 0 => false | 1 => false | 2 => true | 3 => true | 4 => true | 5 => false | 6 => false

private def der1B : Fin 7 → Bool
  | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => true

/-- Both threshold components of the Van Ham Booleanization of `derBinRegsRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_derBinRegsRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet derBinRegsArities)
      (booleanizeFun derBinRegsArities_pos derBinRegsRule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_of_finSeqC2 derBinRegsArities_pos derBinRegsRule 0 7
      rfl der0Ord (by decide) der0A der0B fun r x hprev hcur ↦ ?_
    have hx0 : (x 0).1 < 3 := (x 0).2; have hx1 : (x 1).1 < 2 := (x 1).2
    have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 2 := (x 3).2
    have hx4 : (x 4).1 < 2 := (x 4).2; have hx5 : (x 5).1 < 2 := (x 5).2
    rw [Fin.val_zero, Nat.zero_add, Bool.eq_iff_iff, decide_eq_true_eq, derBinRegs_ge1_iff]
    fin_cases r <;>
      simp only [der0Ord, der0A, der0B, vhC2, vanHamMap_apply, Bool.false_eq_true, iff_false,
        iff_true] at hcur ⊢
    · simp only [vanHamBit_eq_false_iff] at hcur; rintro ⟨h5, _⟩; omega
    · have hp0 := hprev 0 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_false_iff_not, not_not] at hp0
      simp only [vanHamBit_eq_true_iff] at hcur
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hp1 := hprev 1 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_true_eq] at hp1
      simp only [vanHamBit_eq_true_iff] at hcur
      rintro ⟨_, h0 | ⟨h2, _⟩⟩ <;> omega
    · have hp1 := hprev 1 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_true_eq] at hp1
      simp only [vanHamBit_eq_true_iff] at hcur
      rintro ⟨_, h0 | ⟨_, h3, _⟩⟩ <;> omega
    · have hp1 := hprev 1 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_true_eq] at hp1
      simp only [vanHamBit_eq_true_iff] at hcur
      rintro ⟨_, h0 | ⟨_, _, h4, _⟩⟩ <;> omega
    · have hp0 := hprev 0 (by decide); have hp1 := hprev 1 (by decide)
      have hp2 := hprev 2 (by decide); have hp3 := hprev 3 (by decide)
      have hp4 := hprev 4 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hp0 hp1 hp2 hp3 hp4
      simp only [vanHamBit_eq_true_iff] at hcur
      exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega, Or.inl (by omega)⟩⟩
    · have hp5 := hprev 5 (by decide)
      simp only [der0Ord, der0A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_true_eq] at hp5
      simp only [vanHamBit_eq_false_iff] at hcur
      rintro ⟨_, h0 | ⟨_, _, _, h01 | h11⟩⟩ <;> omega
  · refine isPartialNestedCanalizing_booleanize_of_finSeqC2 derBinRegsArities_pos derBinRegsRule 1 7
      rfl der1Ord (by decide) der1A der1B fun r x hprev hcur ↦ ?_
    have hx0 : (x 0).1 < 3 := (x 0).2; have hx1 : (x 1).1 < 2 := (x 1).2
    have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 2 := (x 3).2
    have hx4 : (x 4).1 < 2 := (x 4).2; have hx5 : (x 5).1 < 2 := (x 5).2
    rw [Fin.val_one, show (1 + 1 : ℕ) = 2 from rfl, Bool.eq_iff_iff, decide_eq_true_eq,
      derBinRegs_ge2_iff]
    fin_cases r <;>
      simp only [der1Ord, der1A, der1B, vhC2, vanHamMap_apply, Bool.false_eq_true, iff_false,
        iff_true] at hcur ⊢
    · simp only [vanHamBit_eq_false_iff] at hcur; rintro ⟨h0, _⟩; omega
    · simp only [vanHamBit_eq_false_iff] at hcur; rintro ⟨h0, _⟩; omega
    · simp only [vanHamBit_eq_true_iff] at hcur; rintro ⟨_, h2, _⟩; omega
    · simp only [vanHamBit_eq_true_iff] at hcur; rintro ⟨_, _, h3, _⟩; omega
    · simp only [vanHamBit_eq_true_iff] at hcur; rintro ⟨_, _, _, h4, _⟩; omega
    · simp only [vanHamBit_eq_false_iff] at hcur; rintro ⟨_, _, _, _, h5⟩; omega
    · have hp1 := hprev 1 (by decide); have hp2 := hprev 2 (by decide)
      have hp3 := hprev 3 (by decide); have hp4 := hprev 4 (by decide)
      have hp5 := hprev 5 (by decide)
      simp only [der1Ord, der1A, vhC2, vanHamMap_apply, vanHamBit_def, ne_eq,
        decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hp1 hp2 hp3 hp4 hp5
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Arity vector `[3, 3, 2, 3, 2, 2]` for `E2F1` (`CHEK`, `ATM`, `RAS`, `E2F3`, `RB1`, `RBL2`). -/
abbrev e2f1Arities : Fin 6 → ℕ := ![3, 3, 2, 3, 2, 2]
lemma e2f1Arities_pos : ∀ i, 0 < e2f1Arities i := by decide
/-- Compiled multivalued rule for `E2F1` (`tab:MVrulesC2`). -/
def e2f1Rule (x : (i : Fin 6) → Fin (e2f1Arities i)) : Fin 3 :=
  if ((¬ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∧ ((x 2).1 = 1 ∨ 1 ≤ (x 3).1)) ∨
        ((x 0).1 = 2 ∧ (x 1).1 = 2 ∧ (x 2).1 = 0 ∧ (x 3).1 = 1)) ∧
      (x 4).1 = 0 ∧ (x 5).1 = 0 then 1
  else if (x 4).1 = 0 ∧ (x 5).1 = 0 ∧ (x 1).1 = 2 ∧ (x 0).1 = 2 ∧
      ((x 2).1 = 1 ∨ (x 3).1 = 2) then 2 else 0
/-- Definitional unfolding of `e2f1Rule`. -/
lemma e2f1Rule_def (x : (i : Fin 6) → Fin (e2f1Arities i)) :
    e2f1Rule x = if ((¬ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∧ ((x 2).1 = 1 ∨ 1 ≤ (x 3).1)) ∨
          ((x 0).1 = 2 ∧ (x 1).1 = 2 ∧ (x 2).1 = 0 ∧ (x 3).1 = 1)) ∧
        (x 4).1 = 0 ∧ (x 5).1 = 0 then 1
      else if (x 4).1 = 0 ∧ (x 5).1 = 0 ∧ (x 1).1 = 2 ∧ (x 0).1 = 2 ∧
        ((x 2).1 = 1 ∨ (x 3).1 = 2) then 2 else 0 := rfl
@[simp, grind =] lemma e2f1Rule_apply (x : (i : Fin 6) → Fin (e2f1Arities i)) :
    e2f1Rule x = if ((¬ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∧ ((x 2).1 = 1 ∨ 1 ≤ (x 3).1)) ∨
          ((x 0).1 = 2 ∧ (x 1).1 = 2 ∧ (x 2).1 = 0 ∧ (x 3).1 = 1)) ∧
        (x 4).1 = 0 ∧ (x 5).1 = 0 then 1
      else if (x 4).1 = 0 ∧ (x 5).1 = 0 ∧ (x 1).1 = 2 ∧ (x 0).1 = 2 ∧
        ((x 2).1 = 1 ∨ (x 3).1 = 2) then 2 else 0 := rfl
/-- `e2f1Rule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_e2f1Rule : ¬ IsWeaklyNestedCanalizingFun e2f1Rule :=
  not_isWeaklyNestedCanalizing_of_orSwitchC2 0 2 3 (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨2, by decide⟩ (fun i ↦ ⟨if i = 1 then 2 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `e2f1Rule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_e2f1Rule : ¬ IsSoftlyNestedCanalizingFun e2f1Rule :=
  fun h ↦ not_isWeaklyNestedCanalizing_e2f1Rule h.isWeaklyNestedCanalizingFun
/-- `e2f1Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_e2f1Rule : ¬ IsMixedNC (Nat.zero_lt_succ 5) e2f1Rule :=
  fun h ↦ not_isSoftlyNestedCanalizing_e2f1Rule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `e2f1Rule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_e2f1Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet e2f1Arities)
      (booleanizeFun e2f1Arities_pos e2f1Rule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_conjDisjC2 e2f1Arities_pos e2f1Rule 0 9 rfl
      ![vhC2 4 0, vhC2 5 0, vhC2 2 0, vhC2 3 0, vhC2 0 0, vhC2 0 1, vhC2 1 0, vhC2 1 1, vhC2 3 1]
      (by decide) 2 2 ![true, true, true, true, false, false, false, false, false] fun x ↦ ?_
    have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 3 := (x 3).2
    have hx4 : (x 4).1 < 2 := (x 4).2; have hx5 : (x 5).1 < 2 := (x 5).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, e2f1Rule, vhC2]
    split_ifs <;> simp_all <;> omega
  · refine isPartialNestedCanalizing_booleanize_conjDisjC2 e2f1Arities_pos e2f1Rule 1 9 rfl
      ![vhC2 0 1, vhC2 1 1, vhC2 4 0, vhC2 5 0, vhC2 2 0, vhC2 3 1, vhC2 0 0, vhC2 1 0, vhC2 3 0]
      (by decide) 4 2 ![false, false, true, true, true, true, false, false, false] fun x ↦ ?_
    have hx0 : (x 0).1 < 3 := (x 0).2; have hx1 : (x 1).1 < 3 := (x 1).2
    have hx2 : (x 2).1 < 2 := (x 2).2; have hx3 : (x 3).1 < 3 := (x 3).2
    have hx4 : (x 4).1 < 2 := (x 4).2; have hx5 : (x 5).1 < 2 := (x 5).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, e2f1Rule, vhC2]
    split_ifs <;> simp_all <;> omega

/-- Arity vector `[3, 2, 2, 2, 2, 2, 2, 2, 2]` for `Spi1`
(`Spi1`, `Runx1`, `Cebpa`, `Cebpb`, `Csf1r`, `Foxo1`, `Ikzf1`, `Gfi1`, `Ebf1`). -/
abbrev spi1Arities : Fin 9 → ℕ := ![3, 2, 2, 2, 2, 2, 2, 2, 2]
lemma spi1Arities_pos : ∀ i, 0 < spi1Arities i := by decide
/-- Multivalued rule for `Spi1` (`tab:MVrulesC2`). -/
def spi1Rule (x : (i : Fin 9) → Fin (spi1Arities i)) : Fin 3 :=
  if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧
        ¬ ((((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
          ((x 5).1 = 1 ∧ (x 6).1 = 0) ∨ (x 7).1 = 0)) ∨
      ((x 5).1 = 1 ∧ (x 8).1 = 1 ∧ (x 6).1 = 1 ∧ ¬ (1 ≤ (x 0).1 ∨ (x 1).1 = 1)) then 1
  else if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
      (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ¬ ((x 7).1 = 1 ∨ ((x 5).1 = 1 ∧ (x 6).1 = 1))) then 2 else 0
/-- Definitional unfolding of `spi1Rule`. -/
lemma spi1Rule_def (x : (i : Fin 9) → Fin (spi1Arities i)) :
    spi1Rule x = if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧
          ¬ ((((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
            ((x 5).1 = 1 ∧ (x 6).1 = 0) ∨ (x 7).1 = 0)) ∨
        ((x 5).1 = 1 ∧ (x 8).1 = 1 ∧ (x 6).1 = 1 ∧ ¬ (1 ≤ (x 0).1 ∨ (x 1).1 = 1)) then 1
      else if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
        (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ¬ ((x 7).1 = 1 ∨ ((x 5).1 = 1 ∧ (x 6).1 = 1))) then 2
      else 0 := rfl
@[simp, grind =] lemma spi1Rule_apply (x : (i : Fin 9) → Fin (spi1Arities i)) :
    spi1Rule x = if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧
          ¬ ((((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
            ((x 5).1 = 1 ∧ (x 6).1 = 0) ∨ (x 7).1 = 0)) ∨
        ((x 5).1 = 1 ∧ (x 8).1 = 1 ∧ (x 6).1 = 1 ∧ ¬ (1 ≤ (x 0).1 ∨ (x 1).1 = 1)) then 1
      else if (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) ∧ (x 4).1 = 1) ∨
        (1 ≤ (x 0).1 ∧ (x 1).1 = 1 ∧ ¬ ((x 7).1 = 1 ∨ ((x 5).1 = 1 ∧ (x 6).1 = 1))) then 2
      else 0 := rfl
/-- `spi1Rule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_spi1Rule : ¬ IsWeaklyNestedCanalizingFun spi1Rule :=
  not_isWeaklyNestedCanalizing_of_subbox2C2 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if 5 ≤ i.1 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `spi1Rule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_spi1Rule : ¬ IsSoftlyNestedCanalizingFun spi1Rule :=
  fun h ↦ not_isWeaklyNestedCanalizing_spi1Rule h.isWeaklyNestedCanalizingFun
/-- `spi1Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_spi1Rule : ¬ IsMixedNC (Nat.zero_lt_succ 8) spi1Rule :=
  fun h ↦ not_isSoftlyNestedCanalizing_spi1Rule (isSoftlyNestedCanalizing_of_isMixedNC h)

private def spi1Pt (a b : ℕ) (ha : a < 3 := by decide) (hb : b < 2 := by decide) :
    (i : Fin 9) → Fin (spi1Arities i)
  | 0 => ⟨a, ha⟩
  | 1 => ⟨b, hb⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨1, by decide⟩
  | 7 => ⟨1, by decide⟩
  | 8 => ⟨1, by decide⟩

private def spi1Pts : Fin 6 → (i : Fin 9) → Fin (spi1Arities i)
  | 0 => spi1Pt 0 0
  | 1 => spi1Pt 0 1
  | 2 => spi1Pt 1 0
  | 3 => spi1Pt 1 1
  | 4 => spi1Pt 2 0
  | 5 => spi1Pt 2 1

/-- Not all threshold components of the Van Ham Booleanization of `spi1Rule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_spi1Rule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet spi1Arities)
      (booleanizeFun spi1Arities_pos spi1Rule a)) :=
  not_isPartialNestedCanalizing_of_blocked_subboxC2 spi1Arities_pos 0 spi1Pts
    {vhC2 0 0, vhC2 0 1, vhC2 1 0}
    (by decide) (by decide) (by decide)

end TableC2

end Papers.arxiv_2305_13766.BioRule
