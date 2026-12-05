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
# Appendix Table `tab:MVrulesC1` Biological Rules (`arXiv:2305.13766`)

Formalizes all 16 multivalued biological regulatory rules from Appendix Table `tab:MVrulesC1` of
Remy–Ruet (`arXiv:2305.13766`), together with the repaired `CDH1` variant (`cdh1RepairedRule`) and
the priority-1 variant of `Tkv` (`tkvPriority1Rule`). For every rule, all four canalization
statuses are proved in Lean under standard Lean axioms: multivalued nested canalization
(`IsMixedNC`), soft nested canalization (`IsSoftlyNestedCanalizingFun`), weak nested canalization
(`IsWeaklyNestedCanalizingFun`), and nested canalization of both threshold components of its Van
Ham Booleanization (`BooleanFunction.IsPartialNestedCanalizing` on `admissibleSet`).

## Main declarations

- **Situation (a) rules in `tab:MVrulesC1`**:
  `mGrRule`, `cGrRule`, `eSplRule` (NC, SNC, WNC, and Booleanized NC).
- **Situation (b) rules in `tab:MVrulesC1`**:
  `mNntRule`, `mTrRule`, `cTrRule`, `tkvRule`, `tkvPriority1Rule`, `stat5Rule` (not NC, SNC, WNC,
  and Booleanized NC).
- **Situation (c) rules in `tab:MVrulesC1`**:
  `mNadphNadpRule`, `cCaRule`, `rasRule`, `hopRule`, `madMedRule`, `vimRule`, `emtRule`, and the
  repaired `cdh1RepairedRule` (not WNC, not SNC, not NC, and Booleanized NC).
- **Situation (d) discrepancy in `tab:MVrulesC1`**:
  `cdh1Rule` (compiled `CDH1` rule in `tab:MVrulesC1`: threshold `a = 1`, corresponding to
  `CDH1 ≥ 2`, equals `BooleanFunction.xorBool` on `{0, 1}^2` and is not partial NC).

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{tab:MVrulesC1}` (and `\label{tab:MVnodesA}`): `mNntRule`, `mNadphNadpRule`, `mGrRule`,
  `mTrRule`, `cCaRule`, `cGrRule`, `cTrRule`, `rasRule`, `tkvRule`, `hopRule`, `madMedRule`,
  `eSplRule`, `vimRule`, `cdh1Rule`, `emtRule`, `stat5Rule`.

## Formalization Notes

1. In Table `\label{tab:MVnodesC}`, `CDH1` is classified in Situation (c) (not WNC, Booleanized
   NC). However, the compiled rule for `CDH1` in Table `\label{tab:MVrulesC1}` assigns level `1`
   to `¬ZEB1 ∧ ¬SNAIL1` and level `2` to `(SNAIL1 ∨ ZEB1) ∧ ¬(ZEB1 ∧ SNAIL1)`, whose second
   Booleanized threshold component (`CDH1 ≥ 2`) is exclusive-or on `{0, 1}^2` and is therefore
   not partial NC (`not_isPartialNestedCanalizing_booleanize_cdh1Rule`). Swapping levels `1` and
   `2` restores Situation (c) (`isPartialNestedCanalizing_booleanize_cdh1RepairedRule`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766.BioRule

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Private Helpers -/

section Helpers

private def pairPtC1 {k : Fin 2 → ℕ} (a : Fin (k 0)) (b : Fin (k 1)) : (i : Fin 2) → Fin (k i)
  | 0 => a | 1 => b

private abbrev vhC1 {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (j : ℕ)
    (hj : j < k i - 1 := by decide) : VanHamIndex k := ⟨i, ⟨j, hj⟩⟩

private lemma pair_subset_intRangeC1 {m : ℕ} (u v : Fin m) :
    ({(u.1 : ℤ), (v.1 : ℤ)} : Finset ℤ) ⊆ intRange m := fun _ hz ↦ by
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact mem_intRange_iff.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_singleton.mp h]; exact mem_intRange_iff.mpr ⟨by omega, by omega⟩

private lemma isSegment_Iic_zeroC1 {m : ℕ} (hm : 2 ≤ m) :
    IsSegment (Finset.Iic (⟨0, by omega⟩ : Fin m)) := by
  rw [isSegment_iff]
  refine ⟨⟨⟨0, by omega⟩, Finset.mem_Iic.mpr le_rfl⟩, ?_, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
  intro heq; have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.Iic ⟨0, by omega⟩ :=
    heq ▸ Finset.mem_univ _
  rw [Finset.mem_Iic, Fin.le_def] at h1; simp at h1

private lemma isSegment_Iic_oneC1 {m : ℕ} (hm : 3 ≤ m) :
    IsSegment (Finset.Iic (⟨1, by omega⟩ : Fin m)) := by
  rw [isSegment_iff]
  refine ⟨⟨⟨1, by omega⟩, Finset.mem_Iic.mpr le_rfl⟩, ?_, Or.inl ⟨⟨1, by omega⟩, rfl⟩⟩
  intro heq; have h2 : (⟨2, by omega⟩ : Fin m) ∈ Finset.Iic ⟨1, by omega⟩ :=
    heq ▸ Finset.mem_univ _
  rw [Finset.mem_Iic, Fin.le_def] at h2; simp at h2

private lemma isSegment_Ici_oneC1 {m : ℕ} (hm : 2 ≤ m) :
    IsSegment (Finset.Ici (⟨1, by omega⟩ : Fin m)) := by
  rw [isSegment_iff]
  refine ⟨⟨⟨1, by omega⟩, Finset.mem_Ici.mpr le_rfl⟩, ?_, Or.inr ⟨⟨1, by omega⟩, rfl⟩⟩
  intro heq; have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.Ici ⟨1, by omega⟩ :=
    heq ▸ Finset.mem_univ _
  rw [Finset.mem_Ici, Fin.le_def] at h0; simp at h0

private lemma not_isMixedNC_of_fiber3C1 {n : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} (v : (i : Fin n) → Fin (k i))
    (i₀ : Fin n) (x₀ x₁ x₂ : Fin (k i₀))
    (h01 : f (Function.update v i₀ x₀) ≠ f (Function.update v i₀ x₁))
    (h02 : f (Function.update v i₀ x₀) ≠ f (Function.update v i₀ x₂))
    (h12 : f (Function.update v i₀ x₁) ≠ f (Function.update v i₀ x₂)) : ¬ IsMixedNC hn f := by
  intro hnc; have hle := hnc.card_image_fiber_le_two v i₀
  let img := Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x))
  have hsub : {f (Function.update v i₀ x₀), f (Function.update v i₀ x₁),
      f (Function.update v i₀ x₂)} ⊆ img := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcard3 : ({f (Function.update v i₀ x₀), f (Function.update v i₀ x₁),
      f (Function.update v i₀ x₂)} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h12
    · simp [h01, h02]
  have hle3 := (Finset.card_le_card hsub).trans hle; omega

private def peelRemC1 {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℕ)
    (r : Fin K) : Finset ℤ :=
  ((Finset.range (k (v r))).map Nat.castEmbedding) \
    (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image (fun j ↦ (a j : ℤ))

private lemma peelRemC1_eq_peeledSet {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℕ)
    (r : Fin K) :
    peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r = peelRemC1 k v a r := by
  rw [peeledSet_def, peelRemC1, intRange_def]

private lemma isSoftlyNestedCanalizingFun_of_peelC1 {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (K : ℕ) (hK : K = peelLen (fun i ↦ intRange (k i)))
    (v : Fin K → Fin n) (a : Fin K → ℕ) (b : Fin K → Fin 3)
    (hmem : ∀ r : Fin K, (a r : ℤ) ∈ peelRemC1 k v a r)
    (hcard : ∀ r : Fin K, 2 ≤ (peelRemC1 k v a r).card)
    (hext : ∀ r : Fin K, (∀ z ∈ peelRemC1 k v a r, (a r : ℤ) ≤ z) ∨
      (∀ z ∈ peelRemC1 k v a r, z ≤ (a r : ℤ)))
    (heval : ∀ (r : Fin K) (x : (i : Fin n) → Fin (k i)),
      (∀ j < r, (x (v j)).1 ≠ a j) → (x (v r)).1 = a r → f x = b r) :
    IsSoftlyNestedCanalizingFun f := by
  subst hK; rw [isSoftlyNestedCanalizingFun_def,
    isSoftlyNestedCanalizing_iff_exists_peeling (fun i ↦ intRange_nonempty (hk i))]
  refine ⟨v, fun j ↦ (a j : ℤ), b, ?_⟩; rw [isPeelingData_def]; intro r
  have hmem' : (a r : ℤ) ∈ peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r := by
    rw [peelRemC1_eq_peeledSet]; exact hmem r
  have hne : (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).Nonempty := ⟨_, hmem'⟩
  have hcard' : 2 ≤ (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).card := by
    rw [peelRemC1_eq_peeledSet]; exact hcard r
  have hext' : (a r : ℤ) = (peeledSet (fun i ↦ intRange (k i)) v
      (fun j ↦ (a j : ℤ)) r).min' hne ∨
      (a r : ℤ) = (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).max' hne := by
    rcases hext r with hmin | hmax
    · refine Or.inl (le_antisymm (Finset.le_min' _ _ _ fun z hz ↦ ?_) (Finset.min'_le _ _ hmem'))
      rw [peelRemC1_eq_peeledSet] at hz; exact hmin z hz
    · refine Or.inr (le_antisymm (Finset.le_max' _ _ hmem') (Finset.max'_le _ _ _ fun z hz ↦ ?_))
      rw [peelRemC1_eq_peeledSet] at hz; exact hmax z hz
  refine ⟨hne, hcard', hext', fun x hprev hcur ↦ ?_⟩; rw [liftFun_apply]
  refine heval r _ (fun j hj ↦ ?_) ?_
  · have := coe_finEquivIntRange_symm (x (v j)); intro heq; apply hprev j hj; omega
  · have := coe_finEquivIntRange_symm (x (v r)); omega

private lemma not_isWeaklyNestedCanalizing_of_subbox2C1 {n : ℕ} {k : Fin n → ℕ}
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
    · exact hi0 ▸ pair_subset_intRangeC1 a₀ a₁
    · exact hi1 ▸ pair_subset_intRangeC1 b₀ b₁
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

private lemma not_isWeaklyNestedCanalizing_of_orSwitchC1 {n : ℕ} {k : Fin n → ℕ}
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
    · exact hi0 ▸ pair_subset_intRangeC1 a₀ a₁
    · exact hi1 ▸ pair_subset_intRangeC1 b₀ b₁
    · exact hi2 ▸ pair_subset_intRangeC1 c₀ c₁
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

private lemma isPartialNestedCanalizing_booleanize_of_finSeq {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) (f : ((i : Fin n) → Fin (k i)) → Fin 3) (c : Fin 2)
    (K : ℕ) (hK : K = vanHamLen k) (ord : Fin K → VanHamIndex k)
    (hord : Function.Injective ord) (a b : Fin K → Bool)
    (hspec : ∀ (r : Fin K) (x : (i : Fin n) → Fin (k i)),
      (∀ j < r, decide ((ord j).2.1 + 1 ≤ (x (ord j).1).1) ≠ a j) →
      decide ((ord r).2.1 + 1 ≤ (x (ord r).1).1) = a r →
      decide (c.1 + 1 ≤ (f x).1) = b r) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f c) := by
  simp only [← vanHamBit_def, ← vanHamMap_apply] at hspec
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

private lemma not_isPartialNestedCanalizing_of_xor_quadC1 {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3} (c : Fin 2)
    (x₀₀ x₀₁ x₁₀ x₁₁ : (i : Fin n) → Fin (k i)) (ia₀ ia₁ : VanHamIndex k)
    (h00_0 : decide (ia₀.2.1 + 1 ≤ (x₀₀ ia₀.1).1) = false)
    (h01_0 : decide (ia₀.2.1 + 1 ≤ (x₀₁ ia₀.1).1) = false)
    (h10_0 : decide (ia₀.2.1 + 1 ≤ (x₁₀ ia₀.1).1) = true)
    (h11_0 : decide (ia₀.2.1 + 1 ≤ (x₁₁ ia₀.1).1) = true)
    (h00_1 : decide (ia₁.2.1 + 1 ≤ (x₀₀ ia₁.1).1) = false)
    (h01_1 : decide (ia₁.2.1 + 1 ≤ (x₀₁ ia₁.1).1) = true)
    (h10_1 : decide (ia₁.2.1 + 1 ≤ (x₁₀ ia₁.1).1) = false)
    (h11_1 : decide (ia₁.2.1 + 1 ≤ (x₁₁ ia₁.1).1) = true)
    (hagree : ∀ ia, ia ≠ ia₀ → ia ≠ ia₁ →
      vanHamMap k x₀₁ ia = vanHamMap k x₀₀ ia ∧
      vanHamMap k x₁₀ ia = vanHamMap k x₀₀ ia ∧ vanHamMap k x₁₁ ia = vanHamMap k x₀₀ ia)
    (hfx01 : decide (c.1 + 1 ≤ (f x₀₀).1) ≠ decide (c.1 + 1 ≤ (f x₀₁).1))
    (hfx02 : decide (c.1 + 1 ≤ (f x₀₀).1) ≠ decide (c.1 + 1 ≤ (f x₁₀).1))
    (hfx31 : decide (c.1 + 1 ≤ (f x₁₁).1) ≠ decide (c.1 + 1 ≤ (f x₀₁).1))
    (hfx32 : decide (c.1 + 1 ≤ (f x₁₁).1) ≠ decide (c.1 + 1 ≤ (f x₁₀).1)) :
    ¬ BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f c) := by
  simp only [← vanHamBit_def, ← vanHamMap_apply] at h00_0 h01_0 h10_0 h11_0
  simp only [← vanHamBit_def, ← vanHamMap_apply] at h00_1 h01_1 h10_1 h11_1
  classical
  rw [BooleanFunction.isPartialNestedCanalizing_iff]
  rintro ⟨σ, a, b, hwith⟩; rw [BooleanFunction.isPartialNestedCanalizingWith_iff] at hwith
  let S : Finset (Fin (Fintype.card (VanHamIndex k))) := {σ.symm ia₀, σ.symm ia₁}
  let r₀ := S.min' (Finset.insert_nonempty _ _)
  have hr₀_mem : r₀ ∈ S := Finset.min'_mem S (Finset.insert_nonempty _ _)
  have hnot_in : ∀ j, j < r₀ → σ j ≠ ia₀ ∧ σ j ≠ ia₁ := fun j hj ↦ by
    have hjS : j ∉ S := fun hmem ↦ not_lt_of_ge (Finset.min'_le S j hmem) hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
    exact ⟨fun h ↦ hjS.1 (σ.eq_symm_apply.mpr h), fun h ↦ hjS.2 (σ.eq_symm_apply.mpr h)⟩
  let y₀₀ : admissibleSet k := ⟨vanHamMap k x₀₀, vanHamMap_mem_admissibleSet k x₀₀⟩
  let y₀₁ : admissibleSet k := ⟨vanHamMap k x₀₁, vanHamMap_mem_admissibleSet k x₀₁⟩
  have hprev00 : ∀ j < r₀, y₀₀.1 (σ j) ≠ a j := by
    suffices h : ∀ m : ℕ, ∀ j : Fin (Fintype.card (VanHamIndex k)),
        j.1 = m → j < r₀ → y₀₀.1 (σ j) ≠ a j from fun j hj ↦ h j.1 j rfl hj
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hjm hjr hja
      have h00 : ∀ l < j, y₀₀.1 (σ l) ≠ a l := fun l hlj ↦
        ih l.1 (hjm ▸ Fin.lt_def.mp hlj) l rfl (lt_trans hlj hjr)
      have h01 : ∀ l < j, y₀₁.1 (σ l) ≠ a l := fun l hlj ↦ by
        have hl := hnot_in l (lt_trans hlj hjr)
        change vanHamMap k x₀₁ (σ l) ≠ a l; rw [(hagree _ hl.1 hl.2).1]; exact h00 l hlj
      have hj := hnot_in j hjr
      have hj01 : y₀₁.1 (σ j) = a j := by
        change vanHamMap k x₀₁ (σ j) = a j; rw [(hagree _ hj.1 hj.2).1]; exact hja
      have e0 := hwith j y₀₀ h00 hja; have e1 := hwith j y₀₁ h01 hj01
      simp only [booleanizeFun_apply, y₀₀, y₀₁, vanHamInv_vanHamMap] at e0 e1
      exact hfx01 (e0.trans e1.symm)
  have hmatch : ∀ (x x' : (i : Fin n) → Fin (k i)),
      (∀ ia, ia ≠ ia₀ → ia ≠ ia₁ → vanHamMap k x ia = vanHamMap k x₀₀ ia) →
      (∀ ia, ia ≠ ia₀ → ia ≠ ia₁ → vanHamMap k x' ia = vanHamMap k x₀₀ ia) →
      vanHamMap k x (σ r₀) = a r₀ → vanHamMap k x' (σ r₀) = a r₀ →
      decide (c.1 + 1 ≤ (f x).1) = decide (c.1 + 1 ≤ (f x').1) := fun x x' hx hx' hr hr' ↦ by
    let y : admissibleSet k := ⟨vanHamMap k x, vanHamMap_mem_admissibleSet k x⟩
    let y' : admissibleSet k := ⟨vanHamMap k x', vanHamMap_mem_admissibleSet k x'⟩
    have hp : ∀ (z : admissibleSet k),
        (∀ ia, ia ≠ ia₀ → ia ≠ ia₁ → z.1 ia = vanHamMap k x₀₀ ia) →
        ∀ j < r₀, z.1 (σ j) ≠ a j := fun z hz j hj ↦ by
      have hn := hnot_in j hj; rw [hz _ hn.1 hn.2]; exact hprev00 j hj
    have e1 := hwith r₀ y (hp y hx) hr; have e2 := hwith r₀ y' (hp y' hx') hr'
    simp only [booleanizeFun_apply, y, y', vanHamInv_vanHamMap] at e1 e2
    exact e1.trans e2.symm
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr₀_mem
  rcases hr₀_mem with h0 | h1
  · have hσ : σ r₀ = ia₀ := σ.eq_symm_apply.mp h0
    cases ha : a r₀
    · exact hfx01 (hmatch x₀₀ x₀₁ (fun _ _ _ ↦ rfl) (fun ia h1' h2' ↦ (hagree ia h1' h2').1)
        (by rw [hσ, ha]; exact h00_0) (by rw [hσ, ha]; exact h01_0))
    · exact hfx32 (hmatch x₁₁ x₁₀ (fun ia h1' h2' ↦ (hagree ia h1' h2').2.2)
        (fun ia h1' h2' ↦ (hagree ia h1' h2').2.1)
        (by rw [hσ, ha]; exact h11_0) (by rw [hσ, ha]; exact h10_0))
  · have hσ : σ r₀ = ia₁ := σ.eq_symm_apply.mp h1
    cases ha : a r₀
    · exact hfx02 (hmatch x₀₀ x₁₀ (fun _ _ _ ↦ rfl) (fun ia h1' h2' ↦ (hagree ia h1' h2').2.1)
        (by rw [hσ, ha]; exact h00_1) (by rw [hσ, ha]; exact h10_1))
    · exact hfx31 (hmatch x₁₁ x₀₁ (fun ia h1' h2' ↦ (hagree ia h1' h2').2.2)
        (fun ia h1' h2' ↦ (hagree ia h1' h2').1)
        (by rw [hσ, ha]; exact h11_1) (by rw [hσ, ha]; exact h01_1))

end Helpers

/-! ### Table `tab:MVrulesC1` Rules -/

section TableC1

/-- Arity vector `[3, 3]` for `mNNT` (`mNADH_NAD`, `mdH`). -/
abbrev mNntArities : Fin 2 → ℕ := ![3, 3]
lemma mNntArities_pos : ∀ i, 0 < mNntArities i := by decide
/-- Multivalued rule for `mNNT` (`tab:MVrulesC1`):
`1: mNADH_NAD:1 ∧ mdH:1`,
`2: (mNADH_NAD:2 ∧ mdH:1) ∨ (mNADH_NAD:2 ∧ mdH:2) ∨ (mNADH_NAD:1 ∧ mdH:2)`. -/
def mNntRule (x : (i : Fin 2) → Fin (mNntArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 1 then 1
  else if ((x 0).1 = 2 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∨
      ((x 0).1 = 1 ∧ (x 1).1 = 2) then 2 else 0
/-- Definitional unfolding of `mNntRule`. -/
lemma mNntRule_def (x : (i : Fin 2) → Fin (mNntArities i)) :
    mNntRule x = if (x 0).1 = 1 ∧ (x 1).1 = 1 then 1
      else if ((x 0).1 = 2 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 2) then 2 else 0 := rfl
@[simp, grind =] lemma mNntRule_apply (x : (i : Fin 2) → Fin (mNntArities i)) :
    mNntRule x = if (x 0).1 = 1 ∧ (x 1).1 = 1 then 1
      else if ((x 0).1 = 2 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 2 ∧ (x 1).1 = 2) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 2) then 2 else 0 := rfl
/-- `mNntRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mNntRule : ¬ IsMixedNC Nat.zero_lt_two mNntRule :=
  not_isMixedNC_of_fiber3C1 Nat.zero_lt_two (fun i ↦ ⟨1, by fin_cases i <;> decide⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `mNntRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mNntRule : IsSoftlyNestedCanalizingFun mNntRule :=
  isSoftlyNestedCanalizingFun_of_peelC1 mNntArities_pos 4 (by decide)
    ![0, 1, 0, 1] ![0, 0, 2, 1] ![0, 0, 2, 1] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `mNntRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mNntRule : IsWeaklyNestedCanalizingFun mNntRule :=
  isSoftlyNestedCanalizing_mNntRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mNntRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mNntRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mNntArities)
      (booleanizeFun mNntArities_pos mNntRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mNntRule

/-- Arity vector `[3, 2]` for `mNADPH_NADP` (`mNNT`, `mIDH2`). -/
abbrev mNadphNadpArities : Fin 2 → ℕ := ![3, 2]
lemma mNadphNadpArities_pos : ∀ i, 0 < mNadphNadpArities i := by decide
/-- Multivalued rule for `mNADPH_NADP` (`tab:MVrulesC1`):
`1: (¬mNNT ∧ mIDH2) ∨ (mNNT:1 ∧ ¬mIDH2)`, `2: mNNT:2 ∨ (mNNT:1 ∧ mIDH2)`. -/
def mNadphNadpRule (x : (i : Fin 2) → Fin (mNadphNadpArities i)) : Fin 3 :=
  if ((x 0).1 = 0 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0) then 1
  else if (x 0).1 = 2 ∨ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0
/-- Definitional unfolding of `mNadphNadpRule`. -/
lemma mNadphNadpRule_def (x : (i : Fin 2) → Fin (mNadphNadpArities i)) :
    mNadphNadpRule x = if ((x 0).1 = 0 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0) then 1
      else if (x 0).1 = 2 ∨ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0 := rfl
@[simp, grind =] lemma mNadphNadpRule_apply (x : (i : Fin 2) → Fin (mNadphNadpArities i)) :
    mNadphNadpRule x = if ((x 0).1 = 0 ∧ (x 1).1 = 1) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 0) then 1
      else if (x 0).1 = 2 ∨ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0 := rfl
/-- `mNadphNadpRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_mNadphNadpRule :
    ¬ IsWeaklyNestedCanalizingFun mNadphNadpRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, mNadphNadpArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `mNadphNadpRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_mNadphNadpRule :
    ¬ IsSoftlyNestedCanalizingFun mNadphNadpRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_mNadphNadpRule h.isWeaklyNestedCanalizingFun
/-- `mNadphNadpRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mNadphNadpRule : ¬ IsMixedNC Nat.zero_lt_two mNadphNadpRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_mNadphNadpRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `mNadphNadpRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mNadphNadpRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mNadphNadpArities)
      (booleanizeFun mNadphNadpArities_pos mNadphNadpRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq mNadphNadpArities_pos mNadphNadpRule 0 3
      rfl ![vhC1 0 0, vhC1 0 1, vhC1 1 0] (by decide) ![true, true, false] ![true, false, false]
      (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq mNadphNadpArities_pos mNadphNadpRule 1 3
      rfl ![vhC1 0 0, vhC1 0 1, vhC1 1 0] (by decide) ![false, true, false] ![false, true, false]
      (by decide)

/-- Arity vector `[3, 3]` for `mGR` (`mNADPH_NADP`, `mGSH_GSSG`). -/
abbrev mGrArities : Fin 2 → ℕ := ![3, 3]
lemma mGrArities_pos : ∀ i, 0 < mGrArities i := by decide
/-- Multivalued rule for `mGR` (`tab:MVrulesC1`):
`1: (mNADPH_NADP:1 ∨ mNADPH_NADP:2) ∧ (¬mGSH_GSSG ∨ mGSH_GSSG:1)`,
`2: (mNADPH_NADP:1 ∨ mNADPH_NADP:2) ∧ mGSH_GSSG:2`. -/
def mGrRule (x : (i : Fin 2) → Fin (mGrArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ ((x 1).1 = 0 ∨ (x 1).1 = 1) then 1
  else if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ (x 1).1 = 2 then 2 else 0
/-- Definitional unfolding of `mGrRule`. -/
lemma mGrRule_def (x : (i : Fin 2) → Fin (mGrArities i)) :
    mGrRule x = if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ ((x 1).1 = 0 ∨ (x 1).1 = 1) then 1
      else if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ (x 1).1 = 2 then 2 else 0 := rfl
@[simp, grind =] lemma mGrRule_apply (x : (i : Fin 2) → Fin (mGrArities i)) :
    mGrRule x = if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ ((x 1).1 = 0 ∨ (x 1).1 = 1) then 1
      else if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ (x 1).1 = 2 then 2 else 0 := rfl
/-- `mGrRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_mGrRule : IsMixedNC Nat.zero_lt_two mGrRule := by
  rw [isMixedNC_iff]
  let σ : Equiv.Perm (Fin 2) := Equiv.refl _
  let A : (r : Fin 2) → Finset (Fin (mGrArities (σ r))) := fun r ↦ match r with
    | 0 => Finset.Iic ⟨0, by decide⟩
    | 1 => Finset.Iic ⟨1, by decide⟩
  refine ⟨σ, A, ![0, 1, 2], ?_⟩; rw [isMixedNCWith_def]
  have hseg : ∀ r : Fin 2, IsSegment (A r) := fun r ↦ by
    fin_cases r
    · exact isSegment_Iic_zeroC1 (by decide)
    · exact isSegment_Iic_oneC1 (by decide)
  exact ⟨hseg, by decide, by decide⟩
/-- `mGrRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mGrRule : IsSoftlyNestedCanalizingFun mGrRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_mGrRule
/-- `mGrRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mGrRule : IsWeaklyNestedCanalizingFun mGrRule :=
  isSoftlyNestedCanalizing_mGrRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mGrRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mGrRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mGrArities)
      (booleanizeFun mGrArities_pos mGrRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mGrRule

/-- Arity vector `[3, 3]` for `mTR` (`mTRX`, `mNADPH_NADP`). -/
abbrev mTrArities : Fin 2 → ℕ := ![3, 3]
lemma mTrArities_pos : ∀ i, 0 < mTrArities i := by decide
/-- Multivalued rule for `mTR` (`tab:MVrulesC1`):
`1: (mNADPH_NADP:2 ∧ (¬mTRX ∨ mTRX:1)) ∨ mNADPH_NADP:1`, `2: mTRX:2 ∧ mNADPH_NADP:2`. -/
def mTrRule (x : (i : Fin 2) → Fin (mTrArities i)) : Fin 3 :=
  if ((x 1).1 = 2 ∧ ((x 0).1 = 0 ∨ (x 0).1 = 1)) ∨ (x 1).1 = 1 then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 2 then 2 else 0
/-- Definitional unfolding of `mTrRule`. -/
lemma mTrRule_def (x : (i : Fin 2) → Fin (mTrArities i)) :
    mTrRule x = if ((x 1).1 = 2 ∧ ((x 0).1 = 0 ∨ (x 0).1 = 1)) ∨ (x 1).1 = 1 then 1
      else if (x 0).1 = 2 ∧ (x 1).1 = 2 then 2 else 0 := rfl
@[simp, grind =] lemma mTrRule_apply (x : (i : Fin 2) → Fin (mTrArities i)) :
    mTrRule x = if ((x 1).1 = 2 ∧ ((x 0).1 = 0 ∨ (x 0).1 = 1)) ∨ (x 1).1 = 1 then 1
      else if (x 0).1 = 2 ∧ (x 1).1 = 2 then 2 else 0 := rfl
/-- `mTrRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mTrRule : ¬ IsMixedNC Nat.zero_lt_two mTrRule :=
  not_isMixedNC_of_fiber3C1 Nat.zero_lt_two (fun i ↦ ⟨2, by fin_cases i <;> decide⟩) 1
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `mTrRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mTrRule : IsSoftlyNestedCanalizingFun mTrRule :=
  isSoftlyNestedCanalizingFun_of_peelC1 mTrArities_pos 4 (by decide)
    ![1, 0, 0, 1] ![0, 0, 1, 1] ![0, 1, 1, 1] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `mTrRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mTrRule : IsWeaklyNestedCanalizingFun mTrRule :=
  isSoftlyNestedCanalizing_mTrRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mTrRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mTrRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mTrArities)
      (booleanizeFun mTrArities_pos mTrRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mTrRule

/-- Arity vector `[2, 2, 2, 2]` for `cCa` (`IP3R`, `ORAI1`, `TRPM2`, `PMCA`). -/
abbrev cCaArities : Fin 4 → ℕ := ![2, 2, 2, 2]
lemma cCaArities_pos : ∀ i, 0 < cCaArities i := by decide
/-- Multivalued rule for `cCa` (`tab:MVrulesC1`). -/
def cCaRule (x : (i : Fin 4) → Fin (cCaArities i)) : Fin 3 :=
  if (((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
      ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0)) then 1
  else if (((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
      ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
      ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0)) then 2 else 0
/-- Definitional unfolding of `cCaRule`. -/
lemma cCaRule_def (x : (i : Fin 4) → Fin (cCaArities i)) :
    cCaRule x = if (((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0)) then 1
      else if (((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0)) then 2 else 0 := rfl
@[simp, grind =] lemma cCaRule_apply (x : (i : Fin 4) → Fin (cCaArities i)) :
    cCaRule x = if (((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0)) then 1
      else if (((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0) ∨
        ((x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 0)) then 2 else 0 := rfl
/-- `cCaRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_cCaRule : ¬ IsWeaklyNestedCanalizingFun cCaRule :=
  not_isWeaklyNestedCanalizing_of_orSwitchC1 0 1 2 (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ (fun i ↦ ⟨0, cCaArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `cCaRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_cCaRule : ¬ IsSoftlyNestedCanalizingFun cCaRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_cCaRule h.isWeaklyNestedCanalizingFun
/-- `cCaRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cCaRule : ¬ IsMixedNC (Nat.zero_lt_succ 3) cCaRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_cCaRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `cCaRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cCaRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cCaArities)
      (booleanizeFun cCaArities_pos cCaRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq cCaArities_pos cCaRule 0 4 rfl
      ![vhC1 3 0, vhC1 0 0, vhC1 1 0, vhC1 2 0] (by decide) ![true, true, true, false]
      ![false, true, true, false] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq cCaArities_pos cCaRule 1 4 rfl
      ![vhC1 0 0, vhC1 3 0, vhC1 1 0, vhC1 2 0] (by decide) ![false, true, true, false]
      ![false, false, true, false] (by decide)

/-- Arity vector `[3, 3]` for `cGR` (`cNADPH_NADP`, `cGSH_GSSG`). -/
abbrev cGrArities : Fin 2 → ℕ := ![3, 3]
lemma cGrArities_pos : ∀ i, 0 < cGrArities i := by decide
/-- Multivalued rule for `cGR` (`tab:MVrulesC1`):
`1: (cNADPH_NADP:1 ∨ cNADPH_NADP:2) ∧ (¬cGSH_GSSG ∨ cGSH_GSSG:1)`,
`2: (cNADPH_NADP:1 ∨ cNADPH_NADP:2) ∧ cGSH_GSSG:2`. -/
def cGrRule (x : (i : Fin 2) → Fin (cGrArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ ((x 1).1 = 0 ∨ (x 1).1 = 1) then 1
  else if ((x 0).1 = 1 ∨ (x 0).1 = 2) ∧ (x 1).1 = 2 then 2 else 0
/-- Definitional unfolding of `cGrRule`. -/
lemma cGrRule_def (x : (i : Fin 2) → Fin (cGrArities i)) :
    cGrRule x = mGrRule x := rfl
@[simp, grind =] lemma cGrRule_apply (x : (i : Fin 2) → Fin (cGrArities i)) :
    cGrRule x = mGrRule x := rfl
/-- `cGrRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_cGrRule : IsMixedNC Nat.zero_lt_two cGrRule := isMixedNC_mGrRule
/-- `cGrRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_cGrRule : IsSoftlyNestedCanalizingFun cGrRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_cGrRule
/-- `cGrRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_cGrRule : IsWeaklyNestedCanalizingFun cGrRule :=
  isSoftlyNestedCanalizing_cGrRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `cGrRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cGrRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cGrArities)
      (booleanizeFun cGrArities_pos cGrRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_cGrRule

/-- Arity vector `[3, 3]` for `cTR` (`cTRX`, `cNADPH_NADP`). -/
abbrev cTrArities : Fin 2 → ℕ := ![3, 3]
lemma cTrArities_pos : ∀ i, 0 < cTrArities i := by decide
/-- Multivalued rule for `cTR` (`tab:MVrulesC1`):
`1: (cNADPH_NADP:2 ∧ (¬cTRX ∨ cTRX:1)) ∨ cNADPH_NADP:1`, `2: cTRX:2 ∧ cNADPH_NADP:2`. -/
def cTrRule (x : (i : Fin 2) → Fin (cTrArities i)) : Fin 3 :=
  if ((x 1).1 = 2 ∧ ((x 0).1 = 0 ∨ (x 0).1 = 1)) ∨ (x 1).1 = 1 then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 2 then 2 else 0
/-- Definitional unfolding of `cTrRule`. -/
lemma cTrRule_def (x : (i : Fin 2) → Fin (cTrArities i)) :
    cTrRule x = mTrRule x := rfl
@[simp, grind =] lemma cTrRule_apply (x : (i : Fin 2) → Fin (cTrArities i)) :
    cTrRule x = mTrRule x := rfl
/-- `cTrRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cTrRule : ¬ IsMixedNC Nat.zero_lt_two cTrRule := not_isMixedNC_mTrRule
/-- `cTrRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_cTrRule : IsSoftlyNestedCanalizingFun cTrRule :=
  isSoftlyNestedCanalizing_mTrRule
/-- `cTrRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_cTrRule : IsWeaklyNestedCanalizingFun cTrRule :=
  isSoftlyNestedCanalizing_cTrRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `cTrRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cTrRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cTrArities)
      (booleanizeFun cTrArities_pos cTrRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_cTrRule

/-- Arity vector `[3, 2, 2]` for `Ras` (`Sos`, `Sty`, `Gap1`). -/
abbrev rasArities : Fin 3 → ℕ := ![3, 2, 2]
lemma rasArities_pos : ∀ i, 0 < rasArities i := by decide
/-- Multivalued rule for `Ras` (`tab:MVrulesC1`):
`1: (Sos:1 ∧ ¬(Sty ∧ Gap1)) ∨ (Gap1 ∧ Sty ∧ Sos:2)`, `2: Sos:2 ∧ ¬(Sty ∧ Gap1)`. -/
def rasRule (x : (i : Fin 3) → Fin (rasArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1)) ∨
      ((x 2).1 = 1 ∧ (x 1).1 = 1 ∧ (x 0).1 = 2) then 1
  else if (x 0).1 = 2 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1) then 2 else 0
/-- Definitional unfolding of `rasRule`. -/
lemma rasRule_def (x : (i : Fin 3) → Fin (rasArities i)) :
    rasRule x = if ((x 0).1 = 1 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1)) ∨
        ((x 2).1 = 1 ∧ (x 1).1 = 1 ∧ (x 0).1 = 2) then 1
      else if (x 0).1 = 2 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1) then 2 else 0 := rfl
@[simp, grind =] lemma rasRule_apply (x : (i : Fin 3) → Fin (rasArities i)) :
    rasRule x = if ((x 0).1 = 1 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1)) ∨
        ((x 2).1 = 1 ∧ (x 1).1 = 1 ∧ (x 0).1 = 2) then 1
      else if (x 0).1 = 2 ∧ ¬ ((x 1).1 = 1 ∧ (x 2).1 = 1) then 2 else 0 := rfl
/-- `rasRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_rasRule : ¬ IsWeaklyNestedCanalizingFun rasRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 2 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `rasRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_rasRule : ¬ IsSoftlyNestedCanalizingFun rasRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_rasRule h.isWeaklyNestedCanalizingFun
/-- `rasRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_rasRule : ¬ IsMixedNC (Nat.zero_lt_succ 2) rasRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_rasRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `rasRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_rasRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet rasArities)
      (booleanizeFun rasArities_pos rasRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq rasArities_pos rasRule 0 4 rfl
      ![vhC1 0 0, vhC1 0 1, vhC1 1 0, vhC1 2 0] (by decide) ![false, true, false, false]
      ![false, true, true, true] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq rasArities_pos rasRule 1 4 rfl
      ![vhC1 0 0, vhC1 0 1, vhC1 1 0, vhC1 2 0] (by decide) ![false, false, false, false]
      ![false, false, true, true] (by decide)

/-- Arity vector `[3, 2, 2, 2, 2, 2]` for `Tkv` (`Dpp`, `Scw`, `Gbb`, `Punt`, `Sog`, `Tsg`). -/
abbrev tkvArities : Fin 6 → ℕ := ![3, 2, 2, 2, 2, 2]
lemma tkvArities_pos : ∀ i, 0 < tkvArities i := by decide
/-- Multivalued rule for `Tkv` (`tab:MVrulesC1`) with level-2 precedence when `Dpp:2` and a
level-1 ligand coexist: `2: Dpp:2 ∧ Punt ∧ ¬(Sog ∨ Tsg)`,
`1: (Dpp:1 ∨ Scw ∨ Gbb) ∧ Punt ∧ ¬(Sog ∨ Tsg)`. -/
def tkvRule (x : (i : Fin 6) → Fin (tkvArities i)) : Fin 3 :=
  if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2
  else if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
      ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1 else 0
/-- Definitional unfolding of `tkvRule`. -/
lemma tkvRule_def (x : (i : Fin 6) → Fin (tkvArities i)) :
    tkvRule x = if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2
      else if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
        ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1 else 0 := rfl
@[simp, grind =] lemma tkvRule_apply (x : (i : Fin 6) → Fin (tkvArities i)) :
    tkvRule x = if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2
      else if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
        ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1 else 0 := rfl
/-- `tkvRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_tkvRule : ¬ IsMixedNC (Nat.zero_lt_succ 5) tkvRule :=
  not_isMixedNC_of_fiber3C1 (Nat.zero_lt_succ 5)
    (fun i ↦ ⟨if i = 3 then 1 else 0, by fin_cases i <;> decide⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)

private lemma tkv_ctx_of_hprev {v : Fin 7 → Fin 6} {a : Fin 7 → ℕ}
    {x : (i : Fin 6) → Fin (tkvArities i)} {r : Fin 7}
    (hv0 : v 0 = 3) (ha0 : a 0 = 0) (hv1 : v 1 = 4) (ha1 : a 1 = 1)
    (hv2 : v 2 = 5) (ha2 : a 2 = 1) (hr : 3 ≤ r.1)
    (hprev : ∀ j < r, (x (v j)).1 ≠ a j) :
    (x 3).1 = 1 ∧ (x 4).1 = 0 ∧ (x 5).1 = 0 := by
  have h3 := hv0 ▸ ha0 ▸ hprev 0 (Fin.lt_def.mpr (by omega))
  have h4 := hv1 ▸ ha1 ▸ hprev 1 (Fin.lt_def.mpr (by omega))
  have h5 := hv2 ▸ ha2 ▸ hprev 2 (Fin.lt_def.mpr (by omega))
  have hx3 : (x 3).1 < 2 := (x 3).2
  have hx4 : (x 4).1 < 2 := (x 4).2
  have hx5 : (x 5).1 < 2 := (x 5).2
  omega

/-- `tkvRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_tkvRule : IsSoftlyNestedCanalizingFun tkvRule := by
  refine isSoftlyNestedCanalizingFun_of_peelC1 tkvArities_pos 7 (by decide)
    ![3, 4, 5, 0, 0, 1, 2] ![0, 1, 1, 2, 1, 1, 0] ![0, 0, 0, 2, 1, 1, 0]
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) fun r x hprev hcur ↦ ?_
  have hx0 : (x 0).1 < 3 := (x 0).2
  have hx1 : (x 1).1 < 2 := (x 1).2
  have hx2 : (x 2).1 < 2 := (x 2).2
  dsimp only [tkvRule]
  rcases Nat.lt_or_ge r.1 3 with hr3 | hr3
  · rcases r with ⟨r, hr⟩; dsimp at hr3; interval_cases r
    · change (x 3).1 = 0 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 4).1 = 1 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 5).1 = 1 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
  · obtain ⟨h3, h4, h5⟩ := tkv_ctx_of_hprev rfl rfl rfl rfl rfl rfl hr3 hprev
    have h02 : r.1 ≥ 4 → (x 0).1 ≠ 2 := fun h ↦ hprev 3 (Fin.lt_def.mpr (by omega))
    have h01 : r.1 ≥ 5 → (x 0).1 ≠ 1 := fun h ↦ hprev 4 (Fin.lt_def.mpr (by omega))
    have h11 : r.1 ≥ 6 → (x 1).1 ≠ 1 := fun h ↦ hprev 5 (Fin.lt_def.mpr (by omega))
    rcases r with ⟨r, hr⟩; dsimp at hr3 h02 h01 h11; interval_cases r
    · change (x 0).1 = 2 at hcur; change _ = (2 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 0).1 = 1 at hcur; change _ = (1 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 1).1 = 1 at hcur; change _ = (1 : Fin 3)
      have h02' := h02 (by decide); have h01' := h01 (by decide)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 2).1 = 0 at hcur; change _ = (0 : Fin 3)
      have h02' := h02 (by decide); have h01' := h01 (by decide); have h11' := h11 (by decide)
      apply Fin.ext; split_ifs <;> first | rfl | omega
/-- `tkvRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_tkvRule : IsWeaklyNestedCanalizingFun tkvRule :=
  isSoftlyNestedCanalizing_tkvRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `tkvRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_tkvRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet tkvArities)
      (booleanizeFun tkvArities_pos tkvRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_tkvRule

/-- Priority-1 variant of `Tkv` (`tab:MVrulesC1`), evaluating the level-1 clause first. -/
def tkvPriority1Rule (x : (i : Fin 6) → Fin (tkvArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
      ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1
  else if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2 else 0
/-- Definitional unfolding of `tkvPriority1Rule`. -/
lemma tkvPriority1Rule_def (x : (i : Fin 6) → Fin (tkvArities i)) :
    tkvPriority1Rule x = if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
        ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2 else 0 := rfl
@[simp, grind =] lemma tkvPriority1Rule_apply (x : (i : Fin 6) → Fin (tkvArities i)) :
    tkvPriority1Rule x = if ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 ∧
        ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 1
      else if (x 0).1 = 2 ∧ (x 3).1 = 1 ∧ ¬ ((x 4).1 = 1 ∨ (x 5).1 = 1) then 2 else 0 := rfl
/-- `tkvPriority1Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_tkvPriority1Rule : ¬ IsMixedNC (Nat.zero_lt_succ 5) tkvPriority1Rule :=
  not_isMixedNC_of_fiber3C1 (Nat.zero_lt_succ 5)
    (fun i ↦ ⟨if i = 3 then 1 else 0, by fin_cases i <;> decide⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `tkvPriority1Rule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_tkvPriority1Rule :
    IsSoftlyNestedCanalizingFun tkvPriority1Rule := by
  refine isSoftlyNestedCanalizingFun_of_peelC1 tkvArities_pos 7 (by decide)
    ![3, 4, 5, 1, 2, 0, 0] ![0, 1, 1, 1, 1, 2, 1] ![0, 0, 0, 1, 1, 2, 1]
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) fun r x hprev hcur ↦ ?_
  have hx0 : (x 0).1 < 3 := (x 0).2
  have hx1 : (x 1).1 < 2 := (x 1).2
  have hx2 : (x 2).1 < 2 := (x 2).2
  dsimp only [tkvPriority1Rule]
  rcases Nat.lt_or_ge r.1 3 with hr3 | hr3
  · rcases r with ⟨r, hr⟩; dsimp at hr3; interval_cases r
    · change (x 3).1 = 0 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 4).1 = 1 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 5).1 = 1 at hcur; change _ = (0 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
  · obtain ⟨h3, h4, h5⟩ := tkv_ctx_of_hprev rfl rfl rfl rfl rfl rfl hr3 hprev
    have h11 : r.1 ≥ 4 → (x 1).1 ≠ 1 := fun h ↦ hprev 3 (Fin.lt_def.mpr (by omega))
    have h21 : r.1 ≥ 5 → (x 2).1 ≠ 1 := fun h ↦ hprev 4 (Fin.lt_def.mpr (by omega))
    have h02 : r.1 ≥ 6 → (x 0).1 ≠ 2 := fun h ↦ hprev 5 (Fin.lt_def.mpr (by omega))
    rcases r with ⟨r, hr⟩; dsimp at hr3 h11 h21 h02; interval_cases r
    · change (x 1).1 = 1 at hcur; change _ = (1 : Fin 3)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 2).1 = 1 at hcur; change _ = (1 : Fin 3)
      have h11' := h11 (by decide)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 0).1 = 2 at hcur; change _ = (2 : Fin 3)
      have h11' := h11 (by decide); have h21' := h21 (by decide)
      apply Fin.ext; split_ifs <;> first | rfl | omega
    · change (x 0).1 = 1 at hcur; change _ = (1 : Fin 3)
      have h11' := h11 (by decide); have h21' := h21 (by decide); have h02' := h02 (by decide)
      apply Fin.ext; split_ifs <;> first | rfl | omega
/-- `tkvPriority1Rule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_tkvPriority1Rule :
    IsWeaklyNestedCanalizingFun tkvPriority1Rule :=
  isSoftlyNestedCanalizing_tkvPriority1Rule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `tkvPriority1Rule` are partial NC.
-/
theorem isPartialNestedCanalizing_booleanize_tkvPriority1Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet tkvArities)
      (booleanizeFun tkvArities_pos tkvPriority1Rule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_tkvPriority1Rule

/-- Arity vector `[2, 2, 2, 2, 2]` for `Hop` (`Dome`, `ET`, `Stam`, `Hrs`, `Socs36E`). -/
abbrev hopArities : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
lemma hopArities_pos : ∀ i, 0 < hopArities i := by decide
/-- Multivalued rule for `Hop` (`tab:MVrulesC1`):
`1: Dome ∧ ¬ET ∧ [(Stam ∧ Hrs ∧ Socs36E) ∨ (¬(Stam ∧ Hrs) ∧ ¬Socs36E)]`,
`2: Dome ∧ ¬ET ∧ Stam ∧ Hrs ∧ ¬Socs36E`. -/
def hopRule (x : (i : Fin 5) → Fin (hopArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧
      (((x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 1) ∨
        (¬ ((x 2).1 = 1 ∧ (x 3).1 = 1) ∧ (x 4).1 = 0)) then 1
  else if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 0 then 2 else 0
/-- Definitional unfolding of `hopRule`. -/
lemma hopRule_def (x : (i : Fin 5) → Fin (hopArities i)) :
    hopRule x = if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧
        (((x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 1) ∨
          (¬ ((x 2).1 = 1 ∧ (x 3).1 = 1) ∧ (x 4).1 = 0)) then 1
      else if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 0 then 2
      else 0 := rfl
@[simp, grind =] lemma hopRule_apply (x : (i : Fin 5) → Fin (hopArities i)) :
    hopRule x = if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧
        (((x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 1) ∨
          (¬ ((x 2).1 = 1 ∧ (x 3).1 = 1) ∧ (x 4).1 = 0)) then 1
      else if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 ∧ (x 4).1 = 0 then 2
      else 0 := rfl
/-- `hopRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_hopRule : ¬ IsWeaklyNestedCanalizingFun hopRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 2 4 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (fun i ↦ ⟨if i = 0 ∨ i = 3 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `hopRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_hopRule : ¬ IsSoftlyNestedCanalizingFun hopRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_hopRule h.isWeaklyNestedCanalizingFun
/-- `hopRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_hopRule : ¬ IsMixedNC (Nat.zero_lt_succ 4) hopRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_hopRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `hopRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_hopRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet hopArities)
      (booleanizeFun hopArities_pos hopRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq hopArities_pos hopRule 0 5 rfl
      ![vhC1 0 0, vhC1 1 0, vhC1 4 0, vhC1 2 0, vhC1 3 0] (by decide)
      ![false, true, false, false, false] ![false, false, true, false, false] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq hopArities_pos hopRule 1 5 rfl
      ![vhC1 0 0, vhC1 1 0, vhC1 2 0, vhC1 3 0, vhC1 4 0] (by decide)
      ![false, true, false, false, false] ![false, false, false, false, true] (by decide)

/-- Arity vector `[3, 2, 2]` for `MadMed` in `tab:MVrulesC1` (`Tkv`, `Sax`, `Dad`). -/
abbrev madMedArities : Fin 3 → ℕ := ![3, 2, 2]
lemma madMedArities_pos : ∀ i, 0 < madMedArities i := by decide
/-- Multivalued rule for `MadMed` (`tab:MVrulesC1`):
`1: ((Tkv:1 ∨ Sax:1) ∧ ¬Dad:1 ∧ ¬Tkv:2) ∨ (Tkv:2 ∧ Dad:1)`, `2: Tkv:2 ∧ ¬Dad:1`. -/
def madMedRule (x : (i : Fin 3) → Fin (madMedArities i)) : Fin 3 :=
  if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 = 0 ∧ (x 0).1 ≠ 2) ∨
      ((x 0).1 = 2 ∧ (x 2).1 = 1) then 1
  else if (x 0).1 = 2 ∧ (x 2).1 = 0 then 2 else 0
/-- Definitional unfolding of `madMedRule`. -/
lemma madMedRule_def (x : (i : Fin 3) → Fin (madMedArities i)) :
    madMedRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 = 0 ∧ (x 0).1 ≠ 2) ∨
        ((x 0).1 = 2 ∧ (x 2).1 = 1) then 1
      else if (x 0).1 = 2 ∧ (x 2).1 = 0 then 2 else 0 := rfl
@[simp, grind =] lemma madMedRule_apply (x : (i : Fin 3) → Fin (madMedArities i)) :
    madMedRule x = if (((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 = 0 ∧ (x 0).1 ≠ 2) ∨
        ((x 0).1 = 2 ∧ (x 2).1 = 1) then 1
      else if (x 0).1 = 2 ∧ (x 2).1 = 0 then 2 else 0 := rfl
/-- `madMedRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_madMedRule : ¬ IsWeaklyNestedCanalizingFun madMedRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 2 (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, madMedArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `madMedRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_madMedRule : ¬ IsSoftlyNestedCanalizingFun madMedRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_madMedRule h.isWeaklyNestedCanalizingFun
/-- `madMedRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_madMedRule : ¬ IsMixedNC (Nat.zero_lt_succ 2) madMedRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_madMedRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `madMedRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_madMedRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet madMedArities)
      (booleanizeFun madMedArities_pos madMedRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq madMedArities_pos madMedRule 0 4 rfl
      ![vhC1 0 1, vhC1 2 0, vhC1 0 0, vhC1 1 0] (by decide) ![true, true, true, false]
      ![true, false, true, false] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq madMedArities_pos madMedRule 1 4 rfl
      ![vhC1 0 0, vhC1 0 1, vhC1 2 0, vhC1 1 0] (by decide) ![false, false, false, false]
      ![false, false, true, false] (by decide)

/-- Arity vector `[2, 2, 2, 2, 2]` for `E_Spl` (`Nicd`, `Mam`, `H`, `Gro`, `CtBP`). -/
abbrev eSplArities : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
lemma eSplArities_pos : ∀ i, 0 < eSplArities i := by decide
/-- Multivalued rule for `E_Spl` (`tab:MVrulesC1`):
`1: ¬(Nicd ∧ Mam)`, `2: Nicd ∧ Mam ∧ ¬H ∧ ¬Gro ∧ ¬CtBP`. -/
def eSplRule (x : (i : Fin 5) → Fin (eSplArities i)) : Fin 3 :=
  if ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
  else if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 then 2 else 0
/-- Definitional unfolding of `eSplRule`. -/
lemma eSplRule_def (x : (i : Fin 5) → Fin (eSplArities i)) :
    eSplRule x = if ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
      else if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 then 2
      else 0 := rfl
@[simp, grind =] lemma eSplRule_apply (x : (i : Fin 5) → Fin (eSplArities i)) :
    eSplRule x = if ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
      else if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 then 2
      else 0 := rfl
/-- `eSplRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_eSplRule : IsMixedNC (Nat.zero_lt_succ 4) eSplRule := by
  rw [isMixedNC_iff]
  let σ : Equiv.Perm (Fin 5) := Equiv.refl _
  let A : (r : Fin 5) → Finset (Fin (eSplArities (σ r))) := fun r ↦ match r with
    | 0 => Finset.Iic ⟨0, by decide⟩
    | 1 => Finset.Iic ⟨0, by decide⟩
    | 2 => Finset.Ici ⟨1, by decide⟩
    | 3 => Finset.Ici ⟨1, by decide⟩
    | 4 => Finset.Ici ⟨1, by decide⟩
  refine ⟨σ, A, ![1, 1, 0, 0, 0, 2], ?_⟩; rw [isMixedNCWith_def]
  have hseg : ∀ r : Fin 5, IsSegment (A r) := fun r ↦ by
    fin_cases r
    · exact isSegment_Iic_zeroC1 (by decide)
    · exact isSegment_Iic_zeroC1 (by decide)
    · exact isSegment_Ici_oneC1 (by decide)
    · exact isSegment_Ici_oneC1 (by decide)
    · exact isSegment_Ici_oneC1 (by decide)
  exact ⟨hseg, by decide, by decide⟩
/-- `eSplRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_eSplRule : IsSoftlyNestedCanalizingFun eSplRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_eSplRule
/-- `eSplRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_eSplRule : IsWeaklyNestedCanalizingFun eSplRule :=
  isSoftlyNestedCanalizing_eSplRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `eSplRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_eSplRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet eSplArities)
      (booleanizeFun eSplArities_pos eSplRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_eSplRule

/-- Arity vector `[2, 2]` for `VIM` (`SNAIL1`, `ZEB1`). -/
abbrev vimArities : Fin 2 → ℕ := ![2, 2]
lemma vimArities_pos : ∀ i, 0 < vimArities i := by decide
/-- Multivalued rule for `VIM` (`tab:MVrulesC1`):
`1: (SNAIL1 ∨ ZEB1) ∧ ¬(ZEB1 ∧ SNAIL1)`, `2: ZEB1 ∧ SNAIL1`. -/
def vimRule (x : (i : Fin 2) → Fin (vimArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ ¬ ((x 1).1 = 1 ∧ (x 0).1 = 1) then 1
  else if (x 1).1 = 1 ∧ (x 0).1 = 1 then 2 else 0
/-- Definitional unfolding of `vimRule`. -/
lemma vimRule_def (x : (i : Fin 2) → Fin (vimArities i)) :
    vimRule x = if ((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ ¬ ((x 1).1 = 1 ∧ (x 0).1 = 1) then 1
      else if (x 1).1 = 1 ∧ (x 0).1 = 1 then 2 else 0 := rfl
@[simp, grind =] lemma vimRule_apply (x : (i : Fin 2) → Fin (vimArities i)) :
    vimRule x = if ((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ ¬ ((x 1).1 = 1 ∧ (x 0).1 = 1) then 1
      else if (x 1).1 = 1 ∧ (x 0).1 = 1 then 2 else 0 := rfl
/-- `vimRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_vimRule : ¬ IsWeaklyNestedCanalizingFun vimRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, vimArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `vimRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_vimRule : ¬ IsSoftlyNestedCanalizingFun vimRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_vimRule h.isWeaklyNestedCanalizingFun
/-- `vimRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_vimRule : ¬ IsMixedNC Nat.zero_lt_two vimRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_vimRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `vimRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_vimRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet vimArities)
      (booleanizeFun vimArities_pos vimRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq vimArities_pos vimRule 0 2 rfl
      ![vhC1 0 0, vhC1 1 0] (by decide) ![true, false] ![true, false] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq vimArities_pos vimRule 1 2 rfl
      ![vhC1 0 0, vhC1 1 0] (by decide) ![false, false] ![false, false] (by decide)

/-- Arity vector `[2, 2]` for `CDH1` (`ZEB1`, `SNAIL1`). -/
abbrev cdh1Arities : Fin 2 → ℕ := ![2, 2]
lemma cdh1Arities_pos : ∀ i, 0 < cdh1Arities i := by decide
/-- Compiled rule for `CDH1` (`tab:MVrulesC1`):
`1: ¬ZEB1 ∧ ¬SNAIL1`, `2: (SNAIL1 ∨ ZEB1) ∧ ¬(ZEB1 ∧ SNAIL1)`. -/
def cdh1Rule (x : (i : Fin 2) → Fin (cdh1Arities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1
  else if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0
/-- Definitional unfolding of `cdh1Rule`. -/
lemma cdh1Rule_def (x : (i : Fin 2) → Fin (cdh1Arities i)) :
    cdh1Rule x = if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1
      else if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0 := rfl
@[simp, grind =] lemma cdh1Rule_apply (x : (i : Fin 2) → Fin (cdh1Arities i)) :
    cdh1Rule x = if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1
      else if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 2 else 0 := rfl
/-- `cdh1Rule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_cdh1Rule : ¬ IsWeaklyNestedCanalizingFun cdh1Rule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, cdh1Arities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `cdh1Rule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_cdh1Rule : ¬ IsSoftlyNestedCanalizingFun cdh1Rule :=
  fun h ↦ not_isWeaklyNestedCanalizing_cdh1Rule h.isWeaklyNestedCanalizingFun
/-- `cdh1Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cdh1Rule : ¬ IsMixedNC Nat.zero_lt_two cdh1Rule :=
  fun h ↦ not_isSoftlyNestedCanalizing_cdh1Rule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Not all threshold components of the Van Ham Booleanization of `cdh1Rule` are partial NC:
threshold `a = 1` (`CDH1 ≥ 2`) is exclusive-or on `{0, 1}^2`. -/
theorem not_isPartialNestedCanalizing_booleanize_cdh1Rule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cdh1Arities)
      (booleanizeFun cdh1Arities_pos cdh1Rule a)) := fun hall ↦
  not_isPartialNestedCanalizing_of_xor_quadC1 cdh1Arities_pos 1
    (pairPtC1 ⟨0, by decide⟩ ⟨0, by decide⟩) (pairPtC1 ⟨0, by decide⟩ ⟨1, by decide⟩)
    (pairPtC1 ⟨1, by decide⟩ ⟨0, by decide⟩) (pairPtC1 ⟨1, by decide⟩ ⟨1, by decide⟩)
    (vhC1 0 0) (vhC1 1 0)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (fun ia h0 h1 ↦ by rcases ia with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all [vhC1])
    (by decide) (by decide) (by decide) (by decide) (hall 1)

/-- Repaired `CDH1` rule (swapping levels `1` and `2` of `cdh1Rule`):
`1: (SNAIL1 ∨ ZEB1) ∧ ¬(ZEB1 ∧ SNAIL1)`, `2: ¬ZEB1 ∧ ¬SNAIL1`. -/
def cdh1RepairedRule (x : (i : Fin 2) → Fin (cdh1Arities i)) : Fin 3 :=
  if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
  else if (x 0).1 = 0 ∧ (x 1).1 = 0 then 2 else 0
/-- Definitional unfolding of `cdh1RepairedRule`. -/
lemma cdh1RepairedRule_def (x : (i : Fin 2) → Fin (cdh1Arities i)) :
    cdh1RepairedRule x = if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
      else if (x 0).1 = 0 ∧ (x 1).1 = 0 then 2 else 0 := rfl
@[simp, grind =] lemma cdh1RepairedRule_apply (x : (i : Fin 2) → Fin (cdh1Arities i)) :
    cdh1RepairedRule x = if ((x 1).1 = 1 ∨ (x 0).1 = 1) ∧ ¬ ((x 0).1 = 1 ∧ (x 1).1 = 1) then 1
      else if (x 0).1 = 0 ∧ (x 1).1 = 0 then 2 else 0 := rfl
/-- `cdh1RepairedRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_cdh1RepairedRule :
    ¬ IsWeaklyNestedCanalizingFun cdh1RepairedRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, cdh1Arities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `cdh1RepairedRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_cdh1RepairedRule :
    ¬ IsSoftlyNestedCanalizingFun cdh1RepairedRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_cdh1RepairedRule h.isWeaklyNestedCanalizingFun
/-- `cdh1RepairedRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cdh1RepairedRule : ¬ IsMixedNC Nat.zero_lt_two cdh1RepairedRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_cdh1RepairedRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `cdh1RepairedRule` are partial NC.
-/
theorem isPartialNestedCanalizing_booleanize_cdh1RepairedRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cdh1Arities)
      (booleanizeFun cdh1Arities_pos cdh1RepairedRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq cdh1Arities_pos cdh1RepairedRule 0 2 rfl
      ![vhC1 0 0, vhC1 1 0] (by decide) ![false, false] ![true, true] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq cdh1Arities_pos cdh1RepairedRule 1 2 rfl
      ![vhC1 0 0, vhC1 1 0] (by decide) ![true, true] ![false, false] (by decide)

/-- Arity vector `[3, 3]` for `EMT` (`VIM`, `CDH1`). -/
abbrev emtArities : Fin 2 → ℕ := ![3, 3]
lemma emtArities_pos : ∀ i, 0 < emtArities i := by decide
/-- Multivalued rule for `EMT` (`tab:MVrulesC1`):
`1: (VIM ∨ ¬CDH1) ∧ ¬(VIM ∧ ¬CDH1)`, `2: VIM ∧ ¬CDH1`. -/
def emtRule (x : (i : Fin 2) → Fin (emtArities i)) : Fin 3 :=
  if (1 ≤ (x 0).1 ∨ (x 1).1 = 0) ∧ ¬ (1 ≤ (x 0).1 ∧ (x 1).1 = 0) then 1
  else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- Definitional unfolding of `emtRule`. -/
lemma emtRule_def (x : (i : Fin 2) → Fin (emtArities i)) :
    emtRule x = if (1 ≤ (x 0).1 ∨ (x 1).1 = 0) ∧ ¬ (1 ≤ (x 0).1 ∧ (x 1).1 = 0) then 1
      else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0 := rfl
@[simp, grind =] lemma emtRule_apply (x : (i : Fin 2) → Fin (emtArities i)) :
    emtRule x = if (1 ≤ (x 0).1 ∨ (x 1).1 = 0) ∧ ¬ (1 ≤ (x 0).1 ∧ (x 1).1 = 0) then 1
      else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0 := rfl
/-- `emtRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_emtRule : ¬ IsWeaklyNestedCanalizingFun emtRule :=
  not_isWeaklyNestedCanalizing_of_subbox2C1 0 1 (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun i ↦ ⟨0, emtArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide)
/-- `emtRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_emtRule : ¬ IsSoftlyNestedCanalizingFun emtRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_emtRule h.isWeaklyNestedCanalizingFun
/-- `emtRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_emtRule : ¬ IsMixedNC Nat.zero_lt_two emtRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_emtRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `emtRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_emtRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet emtArities)
      (booleanizeFun emtArities_pos emtRule a) := by
  intro a; fin_cases a
  · exact isPartialNestedCanalizing_booleanize_of_finSeq emtArities_pos emtRule 0 4 rfl
      ![vhC1 0 0, vhC1 0 1, vhC1 1 0, vhC1 1 1] (by decide) ![true, true, false, false]
      ![true, false, true, false] (by decide)
  · exact isPartialNestedCanalizing_booleanize_of_finSeq emtArities_pos emtRule 1 4 rfl
      ![vhC1 0 0, vhC1 1 0, vhC1 0 1, vhC1 1 1] (by decide) ![false, true, false, false]
      ![false, false, true, true] (by decide)

/-- Arity vector `[3, 3, 2]` for `STAT5` (`IL4R`, `IL2R`, `IL15R`). -/
abbrev stat5Arities : Fin 3 → ℕ := ![3, 3, 2]
lemma stat5Arities_pos : ∀ i, 0 < stat5Arities i := by decide
/-- Multivalued rule for `STAT5` (`tab:MVrulesC1`):
`1: ¬(IL4R:2 ∨ IL2R:2) ∧ (IL4R:1 ∨ IL2R:1 ∨ IL15R)`, `2: IL4R:2 ∨ IL2R:2`. -/
def stat5Rule (x : (i : Fin 3) → Fin (stat5Arities i)) : Fin 3 :=
  if ¬ ((x 0).1 = 2 ∨ (x 1).1 = 2) ∧ ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) then 1
  else if (x 0).1 = 2 ∨ (x 1).1 = 2 then 2 else 0
/-- Definitional unfolding of `stat5Rule`. -/
lemma stat5Rule_def (x : (i : Fin 3) → Fin (stat5Arities i)) :
    stat5Rule x = if ¬ ((x 0).1 = 2 ∨ (x 1).1 = 2) ∧
        ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) then 1
      else if (x 0).1 = 2 ∨ (x 1).1 = 2 then 2 else 0 := rfl
@[simp, grind =] lemma stat5Rule_apply (x : (i : Fin 3) → Fin (stat5Arities i)) :
    stat5Rule x = if ¬ ((x 0).1 = 2 ∨ (x 1).1 = 2) ∧
        ((x 0).1 = 1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) then 1
      else if (x 0).1 = 2 ∨ (x 1).1 = 2 then 2 else 0 := rfl
/-- `stat5Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_stat5Rule : ¬ IsMixedNC (Nat.zero_lt_succ 2) stat5Rule :=
  not_isMixedNC_of_fiber3C1 (Nat.zero_lt_succ 2) (fun i ↦ ⟨0, stat5Arities_pos i⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `stat5Rule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_stat5Rule : IsSoftlyNestedCanalizingFun stat5Rule :=
  isSoftlyNestedCanalizingFun_of_peelC1 stat5Arities_pos 5 (by decide)
    ![0, 1, 0, 1, 2] ![2, 2, 1, 1, 0] ![2, 2, 1, 1, 0] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `stat5Rule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_stat5Rule : IsWeaklyNestedCanalizingFun stat5Rule :=
  isSoftlyNestedCanalizing_stat5Rule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `stat5Rule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_stat5Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet stat5Arities)
      (booleanizeFun stat5Arities_pos stat5Rule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_stat5Rule

end TableC1

end Papers.arxiv_2305_13766.BioRule
