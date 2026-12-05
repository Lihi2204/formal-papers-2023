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
# Small Multivalued Biological Rules (`arXiv:2305.13766`)

Formalizes all 26 multivalued biological regulatory rules from Appendix Tables `tab:MVrulesS3`
(10 rules), `tab:MVrulesS1` (12 rules), and `tab:MVrulesS2` (4 rules) of Remy–Ruet
(`arXiv:2305.13766`), together with the Section 4.1 text variant `madMedTextRule` (and the
binary-input variant `atmBinRule` illustrating the `ATM`/`CHEK` compiled-rule discrepancy). For
each rule, all four canalization statuses are established in Lean under standard Lean axioms:
multivalued nested canalization (`IsMixedNC`), soft nested canalization
(`IsSoftlyNestedCanalizingFun`), weak nested canalization (`IsWeaklyNestedCanalizingFun`), and
nested canalization of every threshold component of its Van Ham Booleanization
(`BooleanFunction.IsPartialNestedCanalizing` on `admissibleSet`).

## Main declarations

- **Table `tab:MVrulesS3` (8 Situation (a) rules + 2 Situation (d) compiled rules)**:
  `il12rb1Rule`, `il4raRule`, `mGshGssgRule`, `mdHRule`, `mQh2QRule`, `mTrxRule`,
  `cGshGssgRule`, `e2f3Rule`, `atmRule`, `atmBinRule`, `chekRule`, and their four canalization
  theorems (`isMixedNC_*` / `not_isMixedNC_*`, `isSoftlyNestedCanalizing_*` /
  `not_isSoftlyNestedCanalizing_*`, `isWeaklyNestedCanalizing_*` /
  `not_isWeaklyNestedCanalizing_*`, `isPartialNestedCanalizing_booleanize_*` /
  `not_isPartialNestedCanalizing_booleanize_*`).
- **Table `tab:MVrulesS1` + Section 4.1 (13 Situation (b) rules)**:
  `drkRule`, `dsor1Rule`, `riRule`, `pntRule`, `sosRule`, `stat92eRule`, `rafRule`, `twiRule`,
  `mCaRule`, `mGpxRule`, `cTrxRule`, `cGpxRule`, `madMedTextRule`, and their four canalization
  theorems (`not_isMixedNC_*`, `isSoftlyNestedCanalizing_*`, `isWeaklyNestedCanalizing_*`,
  `isPartialNestedCanalizing_booleanize_*`).
- **Table `tab:MVrulesS2` (4 Situation (c) rules)**:
  `mNadhNadRule`, `krebsCycleRule`, `il2rRule`, `il4rRule`, and their four canalization theorems
  (`not_isMixedNC_*`, `not_isSoftlyNestedCanalizing_*`, `not_isWeaklyNestedCanalizing_*`,
  `isPartialNestedCanalizing_booleanize_*`).

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{tab:MVrulesS3}` (and `\label{tab:MVnodesA}`): `il12rb1Rule`, `il4raRule`,
  `mGshGssgRule`, `mdHRule`, `mQh2QRule`, `mTrxRule`, `cGshGssgRule`, `e2f3Rule`, `atmRule`,
  `chekRule`.
- `\label{tab:MVrulesS1}` (and `\label{tab:MVnodesB}`): `drkRule`, `dsor1Rule`, `riRule`,
  `pntRule`, `sosRule`, `stat92eRule`, `rafRule`, `twiRule`, `mCaRule`, `mGpxRule`, `cTrxRule`,
  `cGpxRule`.
- `\label{study}` (Section 4.1, `MadMed` text formula): `madMedTextRule`.
- `\label{tab:MVrulesS2}` (and `\label{tab:MVnodesC}`): `mNadhNadRule`, `krebsCycleRule`,
  `il2rRule`, `il4rRule`.

## Formalization Notes

1. In Table `\label{tab:MVrulesS3}` and Table `\label{tab:MVnodesA}`, `ATM` and `CHEK`
   (`CHEK12`) are listed as NC (Situation (a)). However, the compiled rules in
   `\label{tab:MVrulesS3}` (`1: ¬DNAdam ∧ ¬E2F1, 2: DNAdam ∧ E2F1` for `ATM`; `1: ¬ATM ∧ ¬E2F1,
   2: ATM ∧ E2F1` for `CHEK`) are non-WNC (hence non-SNC and non-NC) and have non-NC Van Ham
   Booleanizations at threshold `a = 0` (Situation (d)), both for `[2, 3]` / `[3, 3]` and for
   binary inputs (`atmBinRule`).
2. In Section 4.1, the `MadMed` rule omits the `(Tkv:2 ∧ Dad:1)` disjunct in
   level `1` present in Table `\label{tab:MVrulesC1}`, making `madMedTextRule` SNC (Situation (b))
   rather than Situation (c) as recorded in Table `\label{tab:MVnodesC}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13766.BioRule

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Private Proof Helpers -/

section Helpers

private def pairPt {k : Fin 2 → ℕ} (a : Fin (k 0)) (b : Fin (k 1)) : (i : Fin 2) → Fin (k i)
  | 0 => a | 1 => b

private abbrev vh {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (j : ℕ)
    (hj : j < k i - 1 := by decide) : VanHamIndex k := ⟨i, ⟨j, hj⟩⟩

private lemma pair_subset_intRange {m : ℕ} (u v : Fin m) :
    ({(u.1 : ℤ), (v.1 : ℤ)} : Finset ℤ) ⊆ intRange m := fun _ hz ↦ by
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact mem_intRange_iff.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_singleton.mp h]; exact mem_intRange_iff.mpr ⟨by omega, by omega⟩

private lemma isSegment_Iic_zero {m : ℕ} (hm : 2 ≤ m) :
    IsSegment (Finset.Iic (⟨0, by omega⟩ : Fin m)) := by
  rw [isSegment_iff]
  refine ⟨⟨⟨0, by omega⟩, Finset.mem_Iic.mpr le_rfl⟩, ?_, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
  intro heq; have h1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.Iic ⟨0, by omega⟩ :=
    heq ▸ Finset.mem_univ _
  rw [Finset.mem_Iic, Fin.le_def] at h1; simp at h1

private lemma isSegment_Ici_last {m : ℕ} (hm : 2 ≤ m) :
    IsSegment (Finset.Ici (⟨m - 1, by omega⟩ : Fin m)) := by
  rw [isSegment_iff]
  refine ⟨⟨⟨m - 1, by omega⟩, Finset.mem_Ici.mpr le_rfl⟩, ?_, Or.inr ⟨⟨m - 1, by omega⟩, rfl⟩⟩
  intro heq; have h0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.Ici ⟨m - 1, by omega⟩ :=
    heq ▸ Finset.mem_univ _
  rw [Finset.mem_Ici, Fin.le_def] at h0; simp at h0; omega

private lemma isMixedNC_unary {k : Fin 1 → ℕ} {f : ((i : Fin 1) → Fin (k i)) → Fin 3}
    (A0 : Finset (Fin (k 0))) (hA0 : IsSegment A0) (c₀ c₁ : Fin 3) (hc : c₀ ≠ c₁)
    (hf : ∀ x, f x = if x 0 ∈ A0 then c₀ else c₁) : IsMixedNC Nat.zero_lt_one f := by
  rw [isMixedNC_iff]
  let σ : Equiv.Perm (Fin 1) := Equiv.refl _
  let A : (r : Fin 1) → Finset (Fin (k (σ r))) := fun r ↦ match r with | 0 => A0
  refine ⟨σ, A, ![c₀, c₁], ?_⟩; rw [isMixedNCWith_def]
  refine ⟨(fun r ↦ match r with | 0 => hA0), hc, fun x ↦ ⟨fun r _ hr ↦ ?_, fun hall ↦ ?_⟩⟩
  · match r with | 0 => have hx : x 0 ∈ A0 := hr; simp [hf, hx]
  · have hm : x 0 ∉ A0 := hall 0; simp [hf, hm]

private lemma isMixedNC_twoVar_zeroGate {k : Fin 2 → ℕ} (hk0 : 2 ≤ k 0) (hk1 : 2 ≤ k 1)
    (c₀ c₁ c₂ : Fin 3) (hc : c₁ ≠ c₂) {f : ((i : Fin 2) → Fin (k i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 0 then c₀ else if (x 1).1 = 0 then c₁ else c₂) :
    IsMixedNC Nat.zero_lt_two f := by
  rw [isMixedNC_iff]
  let σ : Equiv.Perm (Fin 2) := Equiv.refl _
  let A : (r : Fin 2) → Finset (Fin (k (σ r))) := fun r ↦
    match r with
    | 0 => Finset.Iic ⟨0, by dsimp [σ]; omega⟩
    | 1 => Finset.Iic ⟨0, by dsimp [σ]; omega⟩
  refine ⟨σ, A, ![c₀, c₁, c₂], ?_⟩; rw [isMixedNCWith_def]
  refine ⟨(fun r ↦ match r with | 0 => isSegment_Iic_zero hk0 | 1 => isSegment_Iic_zero hk1),
    hc, fun x ↦ ⟨fun r hprev hr ↦ ?_, fun hall ↦ ?_⟩⟩
  · match r with
    | 0 =>
      have hx0 : (x 0).1 = 0 := Nat.eq_zero_of_le_zero (Fin.le_def.mp (Finset.mem_Iic.mp hr))
      simp [hf, hx0]
    | 1 =>
      have h0 : (x 0).1 ≠ 0 := fun hz ↦ hprev 0 (by decide)
        (Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [σ]; omega)))
      have hx1 : (x 1).1 = 0 := Nat.eq_zero_of_le_zero (Fin.le_def.mp (Finset.mem_Iic.mp hr))
      simp [hf, h0, hx1]
  · have h0 : (x 0).1 ≠ 0 := fun hz ↦ hall 0
      (Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [σ]; omega)))
    have h1 : (x 1).1 ≠ 0 := fun hz ↦ hall 1
      (Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp [σ]; omega)))
    simp [hf, h0, h1]

private lemma isMixedNC_twoVar_act {k : Fin 2 → ℕ} (hk0 : 2 ≤ k 0) (hk1 : 2 ≤ k 1)
    {f : ((i : Fin 2) → Fin (k i)) → Fin 3}
    (hf : ∀ x, f x = if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 1
      else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0) : IsMixedNC Nat.zero_lt_two f :=
  isMixedNC_twoVar_zeroGate hk0 hk1 0 2 1 (by decide) fun x ↦ by
    apply Fin.ext; rw [hf x]; split_ifs <;> first | rfl | omega

private lemma not_isMixedNC_of_fiber3 {n : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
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

private lemma not_isMixedNC_unary3 {f : ((i : Fin 1) → Fin ((![3] : Fin 1 → ℕ) i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0) :
    ¬ IsMixedNC Nat.zero_lt_one f :=
  not_isMixedNC_of_fiber3 Nat.zero_lt_one (fun i ↦ ⟨0, by fin_cases i; decide⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by simp only [hf]; decide) (by simp only [hf]; decide) (by simp only [hf]; decide)

private def peelRem {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℕ)
    (r : Fin K) : Finset ℤ :=
  ((Finset.range (k (v r))).map Nat.castEmbedding) \
    (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image (fun j ↦ (a j : ℤ))

private lemma peelRem_eq_peeledSet {n K : ℕ} (k : Fin n → ℕ) (v : Fin K → Fin n) (a : Fin K → ℕ)
    (r : Fin K) :
    peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r = peelRem k v a r := by
  rw [peeledSet_def, peelRem, intRange_def]

private lemma isSoftlyNestedCanalizingFun_of_peel {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (K : ℕ) (hK : K = peelLen (fun i ↦ intRange (k i)))
    (v : Fin K → Fin n) (a : Fin K → ℕ) (b : Fin K → Fin 3)
    (hmem : ∀ r : Fin K, (a r : ℤ) ∈ peelRem k v a r)
    (hcard : ∀ r : Fin K, 2 ≤ (peelRem k v a r).card)
    (hext : ∀ r : Fin K, (∀ z ∈ peelRem k v a r, (a r : ℤ) ≤ z) ∨
      (∀ z ∈ peelRem k v a r, z ≤ (a r : ℤ)))
    (heval : ∀ (r : Fin K) (x : (i : Fin n) → Fin (k i)),
      (∀ j < r, (x (v j)).1 ≠ a j) → (x (v r)).1 = a r → f x = b r) :
    IsSoftlyNestedCanalizingFun f := by
  subst hK; rw [isSoftlyNestedCanalizingFun_def,
    isSoftlyNestedCanalizing_iff_exists_peeling (fun i ↦ intRange_nonempty (hk i))]
  refine ⟨v, fun j ↦ (a j : ℤ), b, ?_⟩; rw [isPeelingData_def]; intro r
  have hmem' : (a r : ℤ) ∈ peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r := by
    rw [peelRem_eq_peeledSet]; exact hmem r
  have hne : (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).Nonempty := ⟨_, hmem'⟩
  have hcard' : 2 ≤ (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).card := by
    rw [peelRem_eq_peeledSet]; exact hcard r
  have hext' : (a r : ℤ) = (peeledSet (fun i ↦ intRange (k i)) v
      (fun j ↦ (a j : ℤ)) r).min' hne ∨
      (a r : ℤ) = (peeledSet (fun i ↦ intRange (k i)) v (fun j ↦ (a j : ℤ)) r).max' hne := by
    rcases hext r with hmin | hmax
    · refine Or.inl (le_antisymm (Finset.le_min' _ _ _ fun z hz ↦ ?_) (Finset.min'_le _ _ hmem'))
      rw [peelRem_eq_peeledSet] at hz; exact hmin z hz
    · refine Or.inr (le_antisymm (Finset.le_max' _ _ hmem') (Finset.max'_le _ _ _ fun z hz ↦ ?_))
      rw [peelRem_eq_peeledSet] at hz; exact hmax z hz
  refine ⟨hne, hcard', hext', fun x hprev hcur ↦ ?_⟩; rw [liftFun_apply]
  refine heval r _ (fun j hj ↦ ?_) ?_
  · have := coe_finEquivIntRange_symm (x (v j)); intro heq; apply hprev j hj; omega
  · have := coe_finEquivIntRange_symm (x (v r)); omega

private lemma isSoftlyNestedCanalizing_unary3
    {f : ((i : Fin 1) → Fin ((![3] : Fin 1 → ℕ) i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0) :
    IsSoftlyNestedCanalizingFun f := by
  refine isSoftlyNestedCanalizingFun_of_peel (by decide) 2 (by decide)
    ![0, 0] ![0, 2] ![0, 2] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) fun r x _ hcur ↦ ?_
  fin_cases r <;> simp at hcur ⊢ <;> simp [hf, hcur]

private lemma isSoftlyNestedCanalizing_pair3_gate0
    {f : ((i : Fin 2) → Fin ((![3, 3] : Fin 2 → ℕ) i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 1 ∧ (x 1).1 = 0 then 1
      else if (x 0).1 = 2 ∧ (x 1).1 = 0 then 2 else 0) :
    IsSoftlyNestedCanalizingFun f := by
  refine isSoftlyNestedCanalizingFun_of_peel (by decide) 4 (by decide)
    ![1, 1, 0, 0] ![2, 1, 0, 2] ![0, 0, 0, 2] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) fun r x hprev hcur ↦ ?_
  rw [hf x]; revert r x hprev hcur; decide

private lemma isSoftlyNestedCanalizingFun_binaryCtx {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk0 : k 0 = 3) (hk_bin : ∀ j : Fin m, k j.succ = 2) (req : Fin m → ℕ)
    (hreq : ∀ j : Fin m, req j < 2) {f : ((i : Fin (m + 1)) → Fin (k i)) → Fin 3}
    (hf : ∀ x, (f x).1 = if (∀ j : Fin m, (x j.succ).1 = req j) then (x 0).1 else 0) :
    IsSoftlyNestedCanalizingFun f := by
  have hk_pos : ∀ i, 0 < k i := Fin.cases (by omega) fun j ↦ by rw [hk_bin j]; decide
  have hK : m + 2 = peelLen (fun i ↦ intRange (k i)) := by
    rw [peelLen_eq_sum_card_sub_one (fun i ↦ intRange_nonempty (hk_pos i)), Fin.sum_univ_succ]
    simp [card_intRange, hk0, hk_bin]; omega
  let v : Fin (m + 2) → Fin (m + 1) := fun r ↦ if h : r.1 < m then Fin.succ ⟨r.1, h⟩ else 0
  let a : Fin (m + 2) → ℕ := fun r ↦
    if h : r.1 < m then 1 - req ⟨r.1, h⟩ else if r.1 = m then 0 else 2
  let b : Fin (m + 2) → Fin 3 := fun r ↦ if r.1 < m then 0 else if r.1 = m then 0 else 2
  have hvl : ∀ (r : Fin (m + 2)) (h : r.1 < m), v r = Fin.succ ⟨r.1, h⟩ := fun _ _ ↦ by
    dsimp [v]; split_ifs; rfl
  have hvg : ∀ r : Fin (m + 2), ¬ r.1 < m → v r = 0 := fun _ _ ↦ by dsimp [v]; split_ifs; rfl
  have hal : ∀ (r : Fin (m + 2)) (h : r.1 < m), a r = 1 - req ⟨r.1, h⟩ := fun _ _ ↦ by
    dsimp [a]; split_ifs; rfl
  have ham : ∀ r : Fin (m + 2), r.1 = m → a r = 0 := fun _ _ ↦ by dsimp [a]; split_ifs <;> omega
  have hag : ∀ r : Fin (m + 2), ¬ r.1 < m → r.1 ≠ m → a r = 2 := fun _ _ _ ↦ by
    dsimp [a]; split_ifs; rfl
  have hfilt0 : ∀ r : Fin (m + 2), r.1 ≤ m →
      Finset.univ.filter (fun j : Fin (m + 2) ↦ j < r ∧ v j = v r) = ∅ := fun r hr ↦
    Finset.filter_eq_empty_iff.mpr fun j _ ⟨hj, hvj⟩ ↦ by
      have hjm : j.1 < m := Nat.lt_of_lt_of_le (Fin.lt_def.mp hj) hr
      rw [hvl j hjm] at hvj
      by_cases hrm : r.1 < m
      · rw [hvl r hrm, Fin.ext_iff, Fin.val_succ, Fin.val_succ] at hvj; dsimp at hvj; omega
      · rw [hvg r hrm] at hvj; exact Fin.succ_ne_zero _ hvj
  have hpeel : ∀ r : Fin (m + 2), peelRem k v a r =
      if r.1 < m then intRange 2 else if r.1 = m then intRange 3 else {1, 2} := fun r ↦ by
    by_cases hr1 : r.1 < m
    · rw [peelRem, hfilt0 r (by omega), Finset.image_empty, Finset.sdiff_empty,
        show k (v r) = 2 by rw [hvl r hr1]; exact hk_bin ⟨r.1, hr1⟩, ← intRange_def]
      simp only [hr1, ↓reduceIte]
    · by_cases hr2 : r.1 = m
      · rw [peelRem, hfilt0 r (by omega), Finset.image_empty, Finset.sdiff_empty, hvg r hr1, hk0,
          ← intRange_def]; simp only [hr1, ↓reduceIte]; simp only [hr2, ↓reduceIte]
      · have hvr : v r = 0 := hvg r hr1
        have himg : (Finset.univ.filter (fun j : Fin (m + 2) ↦ j < r ∧ v j = v r)).image
            (fun j ↦ (a j : ℤ)) = {0} := by
          ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          refine ⟨?_, fun hz ↦ ⟨⟨m, by omega⟩, ⟨Fin.lt_def.mpr (by dsimp; omega),
            by rw [hvg _ (by simp), hvr]⟩, by rw [ham _ rfl]; exact hz.symm⟩⟩
          rintro ⟨j, ⟨_, hvj⟩, rfl⟩
          have hnm : ¬ j.1 < m := fun hjm ↦ by
            rw [hvl j hjm, hvr] at hvj; exact Fin.succ_ne_zero _ hvj
          rw [ham j (by omega)]; rfl
        have h3 : (Finset.range 3).map Nat.castEmbedding \ {0} = ({1, 2} : Finset ℤ) := by decide
        rw [peelRem, himg, hvr, hk0, h3]; simp only [hr1, hr2, ↓reduceIte]
  refine isSoftlyNestedCanalizingFun_of_peel hk_pos (m + 2) hK v a b ?_ ?_ ?_ ?_
  · intro r; rw [hpeel r]; dsimp only [a]; split_ifs with h1
    · exact mem_intRange_iff.mpr ⟨by omega, by have := hreq ⟨r.1, h1⟩; omega⟩
    · decide
    · decide
  · intro r; rw [hpeel r]; split_ifs <;> decide
  · intro r; rw [hpeel r]; dsimp only [a]; split_ifs with h1
    · rcases (by have := hreq ⟨r.1, h1⟩; omega : req ⟨r.1, h1⟩ = 0 ∨ req ⟨r.1, h1⟩ = 1) with
        h0 | h0 <;> [right; left] <;> intro z hz <;> (have := mem_intRange_iff.mp hz; omega)
    · left; intro z hz; have := mem_intRange_iff.mp hz; omega
    · right; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega
  · intro r x hprev hcur; apply Fin.ext; rw [hf x]
    by_cases hr1 : r.1 < m
    · have hfalse : ¬ ∀ j : Fin m, (x j.succ).1 = req j := fun hall ↦ by
        have hxj := hall ⟨r.1, hr1⟩; rw [hvl r hr1, hal r hr1] at hcur
        have := hreq ⟨r.1, hr1⟩; omega
      simp [b, hr1, hfalse]
    · have hcond : ∀ j : Fin m, (x j.succ).1 = req j := fun j ↦ by
        have hp := hprev ⟨j.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        rw [hvl _ j.2, hal _ j.2, Fin.eta] at hp
        have hlt : (x j.succ).1 < 2 := hk_bin j ▸ (x j.succ).2; have := hreq j; omega
      by_cases hr2 : r.1 = m
      · rw [hvg r hr1, ham r hr2] at hcur; dsimp only [b]; simp only [hr1, ↓reduceIte]
        simp only [hr2, ↓reduceIte]; simp [hcond, hcur]
      · rw [hvg r hr1, hag r hr1 hr2] at hcur; simp [b, hr1, hr2, hcond, hcur]

private lemma not_isWeaklyNestedCanalizing_of_orSwitch {n : ℕ} {k : Fin n → ℕ}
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
    · exact hi0 ▸ pair_subset_intRange a₀ a₁
    · exact hi1 ▸ pair_subset_intRange b₀ b₁
    · exact hi2 ▸ pair_subset_intRange c₀ c₁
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

private lemma not_isPartialNestedCanalizing_of_xor_quad {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin 3} (c : Fin 2)
    (x₀₀ x₀₁ x₁₀ x₁₁ : (i : Fin n) → Fin (k i)) (ia₀ ia₁ : VanHamIndex k)
    (h00_0 : vanHamMap k x₀₀ ia₀ = false) (h01_0 : vanHamMap k x₀₁ ia₀ = false)
    (h10_0 : vanHamMap k x₁₀ ia₀ = true) (h11_0 : vanHamMap k x₁₁ ia₀ = true)
    (h00_1 : vanHamMap k x₀₀ ia₁ = false) (h01_1 : vanHamMap k x₀₁ ia₁ = true)
    (h10_1 : vanHamMap k x₁₀ ia₁ = false) (h11_1 : vanHamMap k x₁₁ ia₁ = true)
    (hagree : ∀ ia, ia ≠ ia₀ → ia ≠ ia₁ →
      vanHamMap k x₀₁ ia = vanHamMap k x₀₀ ia ∧
      vanHamMap k x₁₀ ia = vanHamMap k x₀₀ ia ∧ vanHamMap k x₁₁ ia = vanHamMap k x₀₀ ia)
    (hfx01 : decide (c.1 + 1 ≤ (f x₀₀).1) ≠ decide (c.1 + 1 ≤ (f x₀₁).1))
    (hfx02 : decide (c.1 + 1 ≤ (f x₀₀).1) ≠ decide (c.1 + 1 ≤ (f x₁₀).1))
    (hfx31 : decide (c.1 + 1 ≤ (f x₁₁).1) ≠ decide (c.1 + 1 ≤ (f x₀₁).1))
    (hfx32 : decide (c.1 + 1 ≤ (f x₁₁).1) ≠ decide (c.1 + 1 ≤ (f x₁₀).1)) :
    ¬ BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f c) := by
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

private lemma vanHamInv_bit_lt {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (y : admissibleSet k) (i : Fin n) (j : Fin (k i - 1)) :
    y.1 ⟨i, j⟩ = true ↔ j.1 < (vanHamInv k hk y.1 i).1 := by
  have hy := vanHamMap_vanHamInv k hk y.1 y.2
  conv_lhs => rw [← hy, vanHamMap_apply]
  rw [vanHamBit_eq_true_iff, Nat.lt_iff_add_one_le]

private lemma vanHamInv_bit_le {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (y : admissibleSet k) (i : Fin n) (j : Fin (k i - 1)) :
    y.1 ⟨i, j⟩ = false ↔ (vanHamInv k hk y.1 i).1 ≤ j.1 := by
  have hy := vanHamMap_vanHamInv k hk y.1 y.2
  conv_lhs => rw [← hy, vanHamMap_apply]
  exact vanHamBit_eq_false_iff k (vanHamInv k hk y.1) ⟨i, j⟩

private lemma isPartialNestedCanalizing_booleanize_conjDisj {n : ℕ} {k : Fin n → ℕ}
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
    · exact (vanHamInv_bit_lt hk y (ord j).1 (ord j).2).mp hv
    · exact (vanHamInv_bit_le hk y (ord j).1 (ord j).2).mp hv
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

private lemma not_isWeaklyNestedCanalizing_diag12 {k : Fin 2 → ℕ}
    (hk0 : 2 ≤ k 0) (hk1 : 2 ≤ k 1) {f : ((i : Fin 2) → Fin (k i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1
      else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0) :
    ¬ IsWeaklyNestedCanalizingFun f := by
  rw [isWeaklyNestedCanalizingFun_def]; intro hwnc
  let Ω' : Fin 2 → Finset ℤ := fun _ ↦ {0, 1}
  have hsub : ∀ i : Fin 2, Ω' i ⊆ intRange (k i) := fun i z hz ↦ by
    have hki : 2 ≤ k i := by fin_cases i <;> assumption
    simp only [Ω', Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact mem_intRange_iff.mpr ⟨by omega, by omega⟩
  have hne : ∀ i : Fin 2, (Ω' i).Nonempty := fun _ ↦ ⟨0, by simp [Ω']⟩
  have hcard : 1 < Fintype.card (Domain Ω') := (one_lt_card_domain_iff Ω' hne).mpr ⟨0, by decide⟩
  cases hwnc.restrict_subset hsub hne with
  | base _ _ _ hc => omega
  | step _ _ _ _ i _ v hv c hcan _ =>
      let pt (a b : ℕ) (ha : (a : ℤ) ∈ Ω' 0) (hb : (b : ℤ) ∈ Ω' 1) : Domain Ω' :=
        fun j ↦ match j with | 0 => ⟨a, ha⟩ | 1 => ⟨b, hb⟩
      have hval : ∀ (a b : ℕ) (ha : (a : ℤ) ∈ Ω' 0) (hb : (b : ℤ) ∈ Ω' 1)
          (ha' : a < k 0) (hb' : b < k 1),
          subsetFun hsub (liftFun f) (pt a b ha hb) = f (pairPt ⟨a, ha'⟩ ⟨b, hb'⟩) :=
        fun a b ha hb ha' hb' ↦ by
          simp only [subsetFun_apply, liftFun_apply]; congr 1; funext j; apply Fin.ext
          apply Nat.cast_injective (R := ℤ); rw [coe_finEquivIntRange_symm, subsetIncl_apply_coe]
          fin_cases j <;> rfl
      have hpair : ∀ {a a' b b' : ℕ} (ha : (a : ℤ) ∈ Ω' 0) (ha' : (a' : ℤ) ∈ Ω' 0)
          (hb : (b : ℤ) ∈ Ω' 1) (hb' : (b' : ℤ) ∈ Ω' 1) (h0a : a < k 0) (h0a' : a' < k 0)
          (h0b : b < k 1) (h0b' : b' < k 1),
          (pt a b ha hb i).1 = v → (pt a' b' ha' hb' i).1 = v →
          f (pairPt ⟨a, h0a⟩ ⟨b, h0b⟩) ≠ f (pairPt ⟨a', h0a'⟩ ⟨b', h0b'⟩) → False :=
        fun ha ha' hb hb' h0a h0a' h0b h0b' e1 e2 hne' ↦ hne' <|
          (hval _ _ ha hb h0a h0b).symm.trans
            ((hcan _ e1).trans ((hcan _ e2).symm.trans (hval _ _ ha' hb' h0a' h0b')))
      have h0 : (0 : ℤ) ∈ Ω' 0 := by simp [Ω']
      have h1 : (1 : ℤ) ∈ Ω' 0 := by simp [Ω']
      have h00 : 0 < k 0 := by omega
      have h01 : 1 < k 0 := by omega
      have h10 : 0 < k 1 := by omega
      have h11 : 1 < k 1 := by omega
      simp only [Ω', Finset.mem_insert, Finset.mem_singleton] at hv
      fin_cases i <;> rcases hv with rfl | rfl
      · exact hpair h0 h0 h0 h1 h00 h00 h10 h11 rfl rfl (by simp [hf, pairPt])
      · exact hpair h1 h1 h0 h1 h01 h01 h10 h11 rfl rfl (by simp [hf, pairPt])
      · exact hpair h0 h1 h0 h0 h00 h01 h10 h10 rfl rfl (by simp [hf, pairPt])
      · exact hpair h0 h1 h1 h1 h00 h01 h11 h11 rfl rfl (by simp [hf, pairPt])

private lemma not_boolNC_diag12 {k : Fin 2 → ℕ} (hk0 : 2 ≤ k 0) (hk1 : 2 ≤ k 1)
    (hk_pos : ∀ i, 0 < k i) {f : ((i : Fin 2) → Fin (k i)) → Fin 3}
    (hf : ∀ x, f x = if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1
      else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0) :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
      (booleanizeFun hk_pos f a)) := by
  intro hall
  let a₀ : Fin (k 0) := ⟨0, by omega⟩; let a₁ : Fin (k 0) := ⟨1, by omega⟩
  let b₀ : Fin (k 1) := ⟨0, by omega⟩; let b₁ : Fin (k 1) := ⟨1, by omega⟩
  let ia₀ : VanHamIndex k := ⟨0, ⟨0, by omega⟩⟩
  let ia₁ : VanHamIndex k := ⟨1, ⟨0, by omega⟩⟩
  refine not_isPartialNestedCanalizing_of_xor_quad hk_pos 0
    (pairPt a₀ b₀) (pairPt a₀ b₁) (pairPt a₁ b₀) (pairPt a₁ b₁) ia₀ ia₁
    (by simp [vanHamMap_apply, ia₀, pairPt, a₀]) (by simp [vanHamMap_apply, ia₀, pairPt, a₀])
    (by simp [vanHamMap_apply, ia₀, pairPt, a₁]) (by simp [vanHamMap_apply, ia₀, pairPt, a₁])
    (by simp [vanHamMap_apply, ia₁, pairPt, b₀]) (by simp [vanHamMap_apply, ia₁, pairPt, b₁])
    (by simp [vanHamMap_apply, ia₁, pairPt, b₀]) (by simp [vanHamMap_apply, ia₁, pairPt, b₁])
    ?_ (by simp [hf, pairPt, a₀, b₀, b₁]) (by simp [hf, pairPt, a₀, a₁, b₀])
    (by simp [hf, pairPt, a₀, a₁, b₁]) (by simp [hf, pairPt, a₁, b₀, b₁]) (hall 0)
  rintro ⟨i, j⟩ h0 h1
  have hge : 1 ≤ j.1 := by
    fin_cases i
    · have hj : j.1 ≠ 0 := fun hj0 ↦ h0 (Sigma.ext rfl (heq_of_eq (Fin.ext hj0))); omega
    · have hj : j.1 ≠ 0 := fun hj0 ↦ h1 (Sigma.ext rfl (heq_of_eq (Fin.ext hj0))); omega
  have hv : ∀ x : (i : Fin 2) → Fin (k i),
      (∀ i, (x i).1 ≤ 1) → vanHamMap k x ⟨i, j⟩ = false := fun x hx ↦ by
    rw [vanHamMap_apply, vanHamBit_eq_false_iff]; exact le_trans (hx i) hge
  simp only [hv (pairPt a₀ b₀) (fun i ↦ by fin_cases i <;> simp [pairPt, a₀, b₀]),
    hv (pairPt a₀ b₁) (fun i ↦ by fin_cases i <;> simp [pairPt, a₀, b₁]),
    hv (pairPt a₁ b₀) (fun i ↦ by fin_cases i <;> simp [pairPt, a₁, b₀]),
    hv (pairPt a₁ b₁) (fun i ↦ by fin_cases i <;> simp [pairPt, a₁, b₁]), and_self]

end Helpers

/-! ### Table `tab:MVrulesS3`: Situation (a) Rules and `ATM`/`CHEK` Discrepancies -/

section TableS3

/-- Arity vector `[2]` for `IL12RB1` (`IRF1`). -/
abbrev il12rb1Arities : Fin 1 → ℕ := ![2]
lemma il12rb1Arities_pos : ∀ i, 0 < il12rb1Arities i := by decide
/-- Multivalued rule for `IL12RB1` (`tab:MVrulesS3`): `1: ¬IRF1`, `2: IRF1`. -/
def il12rb1Rule (x : (i : Fin 1) → Fin (il12rb1Arities i)) : Fin 3 :=
  if (x 0).1 = 0 then 1 else 2
/-- `il12rb1Rule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_il12rb1Rule : IsMixedNC Nat.zero_lt_one il12rb1Rule :=
  isMixedNC_unary (k := il12rb1Arities) (Finset.Iic ⟨0, by decide⟩) (isSegment_Iic_zero (by decide))
    1 2 (by decide) fun x ↦ by
    have hiff : x 0 ∈ Finset.Iic (⟨0, by decide⟩ : Fin (il12rb1Arities 0)) ↔ (x 0).1 = 0 := by
      simp only [Finset.mem_Iic, Fin.le_def]; dsimp; omega
    dsimp only [il12rb1Rule]; simp only [hiff]
/-- `il12rb1Rule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_il12rb1Rule : IsSoftlyNestedCanalizingFun il12rb1Rule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_il12rb1Rule
/-- `il12rb1Rule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_il12rb1Rule : IsWeaklyNestedCanalizingFun il12rb1Rule :=
  isSoftlyNestedCanalizing_il12rb1Rule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `il12rb1Rule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_il12rb1Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il12rb1Arities)
      (booleanizeFun il12rb1Arities_pos il12rb1Rule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_il12rb1Rule

/-- Arity vector `[3]` for `IL4RA` (`STAT5`). -/
abbrev il4raArities : Fin 1 → ℕ := ![3]
lemma il4raArities_pos : ∀ i, 0 < il4raArities i := by decide
/-- Multivalued rule for `IL4RA` (`tab:MVrulesS3`): `1: ¬STAT5:2`, `2: STAT5:2`. -/
def il4raRule (x : (i : Fin 1) → Fin (il4raArities i)) : Fin 3 := if (x 0).1 = 2 then 2 else 1
/-- `il4raRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_il4raRule : IsMixedNC Nat.zero_lt_one il4raRule :=
  isMixedNC_unary (k := il4raArities) (Finset.Ici ⟨2, by decide⟩)
    (by simpa using isSegment_Ici_last (m := il4raArities 0) (by decide)) 2 1 (by decide) fun x ↦ by
    have hx : (x 0).1 < 3 := (x 0).2
    have hiff : x 0 ∈ Finset.Ici (⟨2, by decide⟩ : Fin (il4raArities 0)) ↔ (x 0).1 = 2 := by
      simp only [Finset.mem_Ici, Fin.le_def]; dsimp; omega
    dsimp only [il4raRule]; simp only [hiff]
/-- `il4raRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_il4raRule : IsSoftlyNestedCanalizingFun il4raRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_il4raRule
/-- `il4raRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_il4raRule : IsWeaklyNestedCanalizingFun il4raRule :=
  isSoftlyNestedCanalizing_il4raRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `il4raRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_il4raRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il4raArities)
      (booleanizeFun il4raArities_pos il4raRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_il4raRule

/-- Arity vector `[3, 3]` for `mGSH_GSSG` (`mGR`, `mGPX`). -/
abbrev mGshGssgArities : Fin 2 → ℕ := ![3, 3]
lemma mGshGssgArities_pos : ∀ i, 0 < mGshGssgArities i := by decide
/-- Multivalued rule for `mGSH_GSSG` (`tab:MVrulesS3`): `1: mGR ∧ mGPX`, `2: mGR ∧ ¬mGPX`. -/
def mGshGssgRule (x : (i : Fin 2) → Fin (mGshGssgArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 1 else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- `mGshGssgRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_mGshGssgRule : IsMixedNC Nat.zero_lt_two mGshGssgRule :=
  isMixedNC_twoVar_act (by decide) (by decide) fun _ ↦ rfl
/-- `mGshGssgRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mGshGssgRule : IsSoftlyNestedCanalizingFun mGshGssgRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_mGshGssgRule
/-- `mGshGssgRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mGshGssgRule : IsWeaklyNestedCanalizingFun mGshGssgRule :=
  isSoftlyNestedCanalizing_mGshGssgRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mGshGssgRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mGshGssgRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mGshGssgArities)
      (booleanizeFun mGshGssgArities_pos mGshGssgRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mGshGssgRule

/-- Arity vector `[2, 2]` for `mdH` (`ETC`, `ATPSyn`). -/
abbrev mdHArities : Fin 2 → ℕ := ![2, 2]
lemma mdHArities_pos : ∀ i, 0 < mdHArities i := by decide
/-- Multivalued rule for `mdH` (`tab:MVrulesS3`): `1: ETC ∧ ATPSyn`, `2: ETC ∧ ¬ATPSyn`. -/
def mdHRule (x : (i : Fin 2) → Fin (mdHArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 1 else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- `mdHRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_mdHRule : IsMixedNC Nat.zero_lt_two mdHRule :=
  isMixedNC_twoVar_act (by decide) (by decide) fun _ ↦ rfl
/-- `mdHRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mdHRule : IsSoftlyNestedCanalizingFun mdHRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_mdHRule
/-- `mdHRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mdHRule : IsWeaklyNestedCanalizingFun mdHRule :=
  isSoftlyNestedCanalizing_mdHRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mdHRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mdHRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mdHArities)
      (booleanizeFun mdHArities_pos mdHRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mdHRule

/-- Arity vector `[2, 3]` for `mQH2_Q` (`ETC`, `mdH`). -/
abbrev mQh2QArities : Fin 2 → ℕ := ![2, 3]
lemma mQh2QArities_pos : ∀ i, 0 < mQh2QArities i := by decide
/-- Multivalued rule for `mQH2_Q` (`tab:MVrulesS3`): `1: ETC ∧ ¬mdH`, `2: ETC ∧ mdH`. -/
def mQh2QRule (x : (i : Fin 2) → Fin (mQh2QArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 1 else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0
/-- `mQh2QRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_mQh2QRule : IsMixedNC Nat.zero_lt_two mQh2QRule :=
  isMixedNC_twoVar_zeroGate (by decide) (by decide) 0 1 2 (by decide) fun x ↦ by
    apply Fin.ext; dsimp only [mQh2QRule]; split_ifs <;> first | rfl | omega
/-- `mQh2QRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mQh2QRule : IsSoftlyNestedCanalizingFun mQh2QRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_mQh2QRule
/-- `mQh2QRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mQh2QRule : IsWeaklyNestedCanalizingFun mQh2QRule :=
  isSoftlyNestedCanalizing_mQh2QRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mQh2QRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mQh2QRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mQh2QArities)
      (booleanizeFun mQh2QArities_pos mQh2QRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mQh2QRule

/-- Arity vector `[3, 3]` for `mTRX` (`mTR`, `mROS`). -/
abbrev mTrxArities : Fin 2 → ℕ := ![3, 3]
lemma mTrxArities_pos : ∀ i, 0 < mTrxArities i := by decide
/-- Multivalued rule for `mTRX` (`tab:MVrulesS3`): `1: mTR ∧ mROS`, `2: mTR ∧ ¬mROS`. -/
def mTrxRule (x : (i : Fin 2) → Fin (mTrxArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 1 else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- `mTrxRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_mTrxRule : IsMixedNC Nat.zero_lt_two mTrxRule :=
  isMixedNC_twoVar_act (by decide) (by decide) fun _ ↦ rfl
/-- `mTrxRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mTrxRule : IsSoftlyNestedCanalizingFun mTrxRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_mTrxRule
/-- `mTrxRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mTrxRule : IsWeaklyNestedCanalizingFun mTrxRule :=
  isSoftlyNestedCanalizing_mTrxRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mTrxRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mTrxRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mTrxArities)
      (booleanizeFun mTrxArities_pos mTrxRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mTrxRule

/-- Arity vector `[3, 3]` for `cGSH_GSSG` (`cGR`, `cGPX`). -/
abbrev cGshGssgArities : Fin 2 → ℕ := ![3, 3]
lemma cGshGssgArities_pos : ∀ i, 0 < cGshGssgArities i := by decide
/-- Multivalued rule for `cGSH_GSSG` (`tab:MVrulesS3`): `1: cGR ∧ cGPX`, `2: cGR ∧ ¬cGPX`. -/
def cGshGssgRule (x : (i : Fin 2) → Fin (cGshGssgArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 1 else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- `cGshGssgRule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_cGshGssgRule : IsMixedNC Nat.zero_lt_two cGshGssgRule :=
  isMixedNC_twoVar_act (by decide) (by decide) fun _ ↦ rfl
/-- `cGshGssgRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_cGshGssgRule : IsSoftlyNestedCanalizingFun cGshGssgRule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_cGshGssgRule
/-- `cGshGssgRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_cGshGssgRule : IsWeaklyNestedCanalizingFun cGshGssgRule :=
  isSoftlyNestedCanalizing_cGshGssgRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `cGshGssgRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cGshGssgRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cGshGssgArities)
      (booleanizeFun cGshGssgArities_pos cGshGssgRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_cGshGssgRule

/-- Arity vector `[3, 2, 2]` for `E2F3` (`CHEK`, `RB1`, `RAS`). -/
abbrev e2f3Arities : Fin 3 → ℕ := ![3, 2, 2]
lemma e2f3Arities_pos : ∀ i, 0 < e2f3Arities i := by decide
/-- Multivalued rule for `E2F3` (`tab:MVrulesS3`):
`1: ¬CHEK:2 ∧ ¬RB1 ∧ RAS`, `2: CHEK:2 ∧ ¬RB1 ∧ RAS`. -/
def e2f3Rule (x : (i : Fin 3) → Fin (e2f3Arities i)) : Fin 3 :=
  if (x 0).1 ≠ 2 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 0 ∧ (x 2).1 = 1 then 2 else 0
private def e2f3Perm : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]; invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- `e2f3Rule` is mixed-arity nested canalizing (`IsMixedNC`). -/
theorem isMixedNC_e2f3Rule : IsMixedNC (Nat.zero_lt_succ 2) e2f3Rule := by
  rw [isMixedNC_iff]
  let A : (r : Fin 3) → Finset (Fin (e2f3Arities (e2f3Perm r))) := fun r ↦ match r with
    | 0 => Finset.Ici (⟨1, by decide⟩ : Fin 2) | 1 => Finset.Iic (⟨0, by decide⟩ : Fin 2)
    | 2 => Finset.Ici (⟨2, by decide⟩ : Fin 3)
  refine ⟨e2f3Perm, A, ![0, 0, 2, 1], ?_⟩; rw [isMixedNCWith_def]
  have hseg : ∀ r : Fin 3, IsSegment (A r) := fun r ↦ by
    fin_cases r
    · exact isSegment_Ici_last (by decide)
    · exact isSegment_Iic_zero (by decide)
    · exact isSegment_Ici_last (by decide)
  exact ⟨hseg, by decide, by decide⟩
/-- `e2f3Rule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_e2f3Rule : IsSoftlyNestedCanalizingFun e2f3Rule :=
  isSoftlyNestedCanalizing_of_isMixedNC isMixedNC_e2f3Rule
/-- `e2f3Rule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_e2f3Rule : IsWeaklyNestedCanalizingFun e2f3Rule :=
  isSoftlyNestedCanalizing_e2f3Rule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `e2f3Rule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_e2f3Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet e2f3Arities)
      (booleanizeFun e2f3Arities_pos e2f3Rule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_e2f3Rule

/-- Arity vector `[2, 3]` for `ATM` (`DNAdam`, `E2F1`). -/
abbrev atmArities : Fin 2 → ℕ := ![2, 3]
lemma atmArities_pos : ∀ i, 0 < atmArities i := by decide
/-- Compiled rule for `ATM` (`tab:MVrulesS3`): `1: ¬DNAdam ∧ ¬E2F1`, `2: DNAdam ∧ E2F1`. -/
def atmRule (x : (i : Fin 2) → Fin (atmArities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1 else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0
/-- `atmRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_atmRule : ¬ IsWeaklyNestedCanalizingFun atmRule :=
  not_isWeaklyNestedCanalizing_diag12 (by decide) (by decide) fun _ ↦ rfl
/-- `atmRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_atmRule : ¬ IsSoftlyNestedCanalizingFun atmRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_atmRule h.isWeaklyNestedCanalizingFun
/-- `atmRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_atmRule : ¬ IsMixedNC Nat.zero_lt_two atmRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_atmRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Not all threshold components of the Van Ham Booleanization of `atmRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_atmRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet atmArities)
      (booleanizeFun atmArities_pos atmRule a)) :=
  not_boolNC_diag12 (by decide) (by decide) atmArities_pos fun _ ↦ rfl

/-- Binary-arity variant `[2, 2]` for the `ATM`/`CHEK` compiled rule. -/
abbrev atmBinArities : Fin 2 → ℕ := ![2, 2]
lemma atmBinArities_pos : ∀ i, 0 < atmBinArities i := by decide
/-- Binary-input version of the compiled `ATM`/`CHEK` rule (`1: ¬A ∧ ¬B`, `2: A ∧ B`). -/
def atmBinRule (x : (i : Fin 2) → Fin (atmBinArities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1 else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0
/-- `atmBinRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_atmBinRule : ¬ IsWeaklyNestedCanalizingFun atmBinRule :=
  not_isWeaklyNestedCanalizing_diag12 (by decide) (by decide) fun _ ↦ rfl
/-- `atmBinRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_atmBinRule : ¬ IsSoftlyNestedCanalizingFun atmBinRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_atmBinRule h.isWeaklyNestedCanalizingFun
/-- `atmBinRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_atmBinRule : ¬ IsMixedNC Nat.zero_lt_two atmBinRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_atmBinRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Not all threshold components of the Van Ham Booleanization of `atmBinRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_atmBinRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet atmBinArities)
      (booleanizeFun atmBinArities_pos atmBinRule a)) :=
  not_boolNC_diag12 (by decide) (by decide) atmBinArities_pos fun _ ↦ rfl

/-- Arity vector `[3, 3]` for `CHEK` (`ATM`, `E2F1`). -/
abbrev chekArities : Fin 2 → ℕ := ![3, 3]
lemma chekArities_pos : ∀ i, 0 < chekArities i := by decide
/-- Compiled rule for `CHEK` (`tab:MVrulesS3`): `1: ¬ATM ∧ ¬E2F1`, `2: ATM ∧ E2F1`. -/
def chekRule (x : (i : Fin 2) → Fin (chekArities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 0 then 1 else if 1 ≤ (x 0).1 ∧ 1 ≤ (x 1).1 then 2 else 0
/-- `chekRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_chekRule : ¬ IsWeaklyNestedCanalizingFun chekRule :=
  not_isWeaklyNestedCanalizing_diag12 (by decide) (by decide) fun _ ↦ rfl
/-- `chekRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_chekRule : ¬ IsSoftlyNestedCanalizingFun chekRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_chekRule h.isWeaklyNestedCanalizingFun
/-- `chekRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_chekRule : ¬ IsMixedNC Nat.zero_lt_two chekRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_chekRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Not all threshold components of the Van Ham Booleanization of `chekRule` are partial NC. -/
theorem not_isPartialNestedCanalizing_booleanize_chekRule :
    ¬ (∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet chekArities)
      (booleanizeFun chekArities_pos chekRule a)) :=
  not_boolNC_diag12 (by decide) (by decide) chekArities_pos fun _ ↦ rfl

end TableS3

/-! ### Table `tab:MVrulesS1` and Section 4.1 `MadMed`: Situation (b) Rules -/

section TableS1

/-- Arity vector `[3]` for `Drk` (`Der`). -/
abbrev drkArities : Fin 1 → ℕ := ![3]
lemma drkArities_pos : ∀ i, 0 < drkArities i := by decide
/-- Multivalued rule for `Drk` (`tab:MVrulesS1`): `1: Der:1`, `2: Der:2`. -/
def drkRule (x : (i : Fin 1) → Fin (drkArities i)) : Fin 3 :=
  if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0
/-- `drkRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_drkRule : ¬ IsMixedNC Nat.zero_lt_one drkRule :=
  not_isMixedNC_unary3 fun _ ↦ rfl
/-- `drkRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_drkRule : IsSoftlyNestedCanalizingFun drkRule :=
  isSoftlyNestedCanalizing_unary3 fun _ ↦ rfl
/-- `drkRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_drkRule : IsWeaklyNestedCanalizingFun drkRule :=
  isSoftlyNestedCanalizing_drkRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `drkRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_drkRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet drkArities)
      (booleanizeFun drkArities_pos drkRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_drkRule

/-- Arity vector `[3]` for `Dsor1` (`Raf`). -/
abbrev dsor1Arities : Fin 1 → ℕ := ![3]
lemma dsor1Arities_pos : ∀ i, 0 < dsor1Arities i := by decide
/-- Multivalued rule for `Dsor1` (`tab:MVrulesS1`): `1: Raf:1`, `2: Raf:2`. -/
def dsor1Rule (x : (i : Fin 1) → Fin (dsor1Arities i)) : Fin 3 :=
  if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0
/-- `dsor1Rule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_dsor1Rule : ¬ IsMixedNC Nat.zero_lt_one dsor1Rule :=
  not_isMixedNC_unary3 fun _ ↦ rfl
/-- `dsor1Rule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_dsor1Rule : IsSoftlyNestedCanalizingFun dsor1Rule :=
  isSoftlyNestedCanalizing_unary3 fun _ ↦ rfl
/-- `dsor1Rule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_dsor1Rule : IsWeaklyNestedCanalizingFun dsor1Rule :=
  isSoftlyNestedCanalizing_dsor1Rule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `dsor1Rule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_dsor1Rule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet dsor1Arities)
      (booleanizeFun dsor1Arities_pos dsor1Rule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_dsor1Rule

/-- Arity vector `[3, 2]` for `RI` (`Dsor1`, `Msk`). -/
abbrev riArities : Fin 2 → ℕ := ![3, 2]
lemma riArities_pos : ∀ i, 0 < riArities i := by decide
/-- Multivalued rule for `RI` (`tab:MVrulesS1`): `1: Dsor1:1 ∧ Msk`, `2: Dsor1:2 ∧ Msk`. -/
def riRule (x : (i : Fin 2) → Fin (riArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 1 then 1 else if (x 0).1 = 2 ∧ (x 1).1 = 1 then 2 else 0
/-- `riRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_riRule : ¬ IsMixedNC Nat.zero_lt_two riRule :=
  not_isMixedNC_of_fiber3 Nat.zero_lt_two
    (fun i ↦ ⟨if i = 0 then 0 else 1, by fin_cases i <;> decide⟩) 0 ⟨0, by decide⟩
    ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `riRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_riRule : IsSoftlyNestedCanalizingFun riRule :=
  isSoftlyNestedCanalizingFun_binaryCtx rfl (fun j ↦ by fin_cases j; rfl) (fun _ ↦ 1) (by decide)
    fun x ↦ by
      dsimp only [riRule]; have hx0 : (x 0).1 < 3 := (x 0).2
      have hiff : (∀ j : Fin 1, (x j.succ).1 = 1) ↔ (x 1).1 = 1 :=
        ⟨fun h ↦ h 0, fun h j ↦ by fin_cases j; exact h⟩
      simp only [hiff]; split_ifs <;> first | rfl | omega
/-- `riRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_riRule : IsWeaklyNestedCanalizingFun riRule :=
  isSoftlyNestedCanalizing_riRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `riRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_riRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet riArities)
      (booleanizeFun riArities_pos riRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_riRule

/-- Arity vector `[3]` for `Pnt` (`RI`). -/
abbrev pntArities : Fin 1 → ℕ := ![3]
lemma pntArities_pos : ∀ i, 0 < pntArities i := by decide
/-- Multivalued rule for `Pnt` (`tab:MVrulesS1`): `1: RI:1`, `2: RI:2`. -/
def pntRule (x : (i : Fin 1) → Fin (pntArities i)) : Fin 3 :=
  if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0
/-- `pntRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_pntRule : ¬ IsMixedNC Nat.zero_lt_one pntRule :=
  not_isMixedNC_unary3 fun _ ↦ rfl
/-- `pntRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_pntRule : IsSoftlyNestedCanalizingFun pntRule :=
  isSoftlyNestedCanalizing_unary3 fun _ ↦ rfl
/-- `pntRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_pntRule : IsWeaklyNestedCanalizingFun pntRule :=
  isSoftlyNestedCanalizing_pntRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `pntRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_pntRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet pntArities)
      (booleanizeFun pntArities_pos pntRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_pntRule

/-- Arity vector `[3]` for `Sos` (`Drk`). -/
abbrev sosArities : Fin 1 → ℕ := ![3]
lemma sosArities_pos : ∀ i, 0 < sosArities i := by decide
/-- Multivalued rule for `Sos` (`tab:MVrulesS1`): `1: Drk:1`, `2: Drk:2`. -/
def sosRule (x : (i : Fin 1) → Fin (sosArities i)) : Fin 3 :=
  if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0
/-- `sosRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_sosRule : ¬ IsMixedNC Nat.zero_lt_one sosRule :=
  not_isMixedNC_unary3 fun _ ↦ rfl
/-- `sosRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_sosRule : IsSoftlyNestedCanalizingFun sosRule :=
  isSoftlyNestedCanalizing_unary3 fun _ ↦ rfl
/-- `sosRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_sosRule : IsWeaklyNestedCanalizingFun sosRule :=
  isSoftlyNestedCanalizing_sosRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `sosRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_sosRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet sosArities)
      (booleanizeFun sosArities_pos sosRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_sosRule

/-- Arity vector `[3, 2, 2, 2, 2, 2]` for `Stat92E`
(`Hop`, `Su_var`, `Ptp61F`, `Ken`, `Brwd3`, `Socs44A`). -/
abbrev stat92eArities : Fin 6 → ℕ := ![3, 2, 2, 2, 2, 2]
lemma stat92eArities_pos : ∀ i, 0 < stat92eArities i := by decide
/-- Multivalued rule for `Stat92E` (`tab:MVrulesS1`):
`1: Hop:1 ∧ ϕ`, `2: Hop:2 ∧ ϕ` where `ϕ = ¬Su_var ∧ ¬Ptp61F ∧ ¬Ken ∧ ¬Brwd3 ∧ ¬Socs44A`. -/
def stat92eRule (x : (i : Fin 6) → Fin (stat92eArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ (x 5).1 = 0 then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ (x 5).1 = 0
    then 2 else 0
/-- `stat92eRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_stat92eRule : ¬ IsMixedNC (Nat.zero_lt_succ 5) stat92eRule :=
  not_isMixedNC_of_fiber3 (Nat.zero_lt_succ 5) (fun i ↦ ⟨0, stat92eArities_pos i⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `stat92eRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_stat92eRule : IsSoftlyNestedCanalizingFun stat92eRule :=
  isSoftlyNestedCanalizingFun_binaryCtx rfl (fun j ↦ by fin_cases j <;> rfl) (fun _ ↦ 0) (by decide)
    fun x ↦ by
      dsimp only [stat92eRule]; have hx0 : (x 0).1 < 3 := (x 0).2
      have hiff : (∀ j : Fin 5, (x j.succ).1 = 0) ↔
          (x 1).1 = 0 ∧ (x 2).1 = 0 ∧ (x 3).1 = 0 ∧ (x 4).1 = 0 ∧ (x 5).1 = 0 :=
        ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun h j ↦ by fin_cases j <;> simp [h]⟩
      simp only [hiff]; split_ifs <;> first | rfl | omega
/-- `stat92eRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_stat92eRule : IsWeaklyNestedCanalizingFun stat92eRule :=
  isSoftlyNestedCanalizing_stat92eRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `stat92eRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_stat92eRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet stat92eArities)
      (booleanizeFun stat92eArities_pos stat92eRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_stat92eRule

/-- Arity vector `[3, 2, 2, 2]` for `Raf` (`Ras`, `Cnk`, `Src42`, `Ksr`). -/
abbrev rafArities : Fin 4 → ℕ := ![3, 2, 2, 2]
lemma rafArities_pos : ∀ i, 0 < rafArities i := by decide
/-- Multivalued rule for `Raf` (`tab:MVrulesS1`):
`1: Ras:1 ∧ Cnk ∧ Src42 ∧ Ksr`, `2: Ras:2 ∧ Cnk ∧ Src42 ∧ Ksr`. -/
def rafRule (x : (i : Fin 4) → Fin (rafArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 then 2 else 0
/-- `rafRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_rafRule : ¬ IsMixedNC (Nat.zero_lt_succ 3) rafRule :=
  not_isMixedNC_of_fiber3 (Nat.zero_lt_succ 3)
    (fun i ↦ ⟨if i = 0 then 0 else 1, by fin_cases i <;> decide⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `rafRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_rafRule : IsSoftlyNestedCanalizingFun rafRule :=
  isSoftlyNestedCanalizingFun_binaryCtx rfl (fun j ↦ by fin_cases j <;> rfl) (fun _ ↦ 1) (by decide)
    fun x ↦ by
      dsimp only [rafRule]; have hx0 : (x 0).1 < 3 := (x 0).2
      have hiff : (∀ j : Fin 3, (x j.succ).1 = 1) ↔ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1 :=
        ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h j ↦ by fin_cases j <;> simp [h]⟩
      simp only [hiff]; split_ifs <;> first | rfl | omega
/-- `rafRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_rafRule : IsWeaklyNestedCanalizingFun rafRule :=
  isSoftlyNestedCanalizing_rafRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `rafRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_rafRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet rafArities)
      (booleanizeFun rafArities_pos rafRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_rafRule

/-- Arity vector `[2, 2, 3]` for `Twi` (`Da`, `Emc`, `E_Spl`). -/
abbrev twiArities : Fin 3 → ℕ := ![2, 2, 3]
lemma twiArities_pos : ∀ i, 0 < twiArities i := by decide
/-- Multivalued rule for `Twi` (`tab:MVrulesS1`):
`1: Da ∧ Emc ∧ E_Spl:1`, `2: (Da ∧ ¬Emc) ∨ (Da ∧ Emc ∧ ¬E_Spl)`. -/
def twiRule (x : (i : Fin 3) → Fin (twiArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 then 1
  else if ((x 0).1 = 1 ∧ (x 1).1 = 0) ∨ ((x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 0) then 2 else 0
/-- `twiRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_twiRule : ¬ IsMixedNC (Nat.zero_lt_succ 2) twiRule :=
  not_isMixedNC_of_fiber3 (Nat.zero_lt_succ 2)
    (fun i ↦ ⟨if i = 2 then 0 else 1, by fin_cases i <;> decide⟩) 2
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `twiRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_twiRule : IsSoftlyNestedCanalizingFun twiRule :=
  isSoftlyNestedCanalizingFun_of_peel twiArities_pos 4 (by decide)
    ![0, 1, 2, 2] ![0, 0, 0, 2] ![0, 2, 2, 0] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `twiRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_twiRule : IsWeaklyNestedCanalizingFun twiRule :=
  isSoftlyNestedCanalizing_twiRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `twiRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_twiRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet twiArities)
      (booleanizeFun twiArities_pos twiRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_twiRule

/-- Arity vector `[3]` for `mCa` (`cCa`). -/
abbrev mCaArities : Fin 1 → ℕ := ![3]
lemma mCaArities_pos : ∀ i, 0 < mCaArities i := by decide
/-- Multivalued rule for `mCa` (`tab:MVrulesS1`): `1: cCa:1`, `2: cCa:2`. -/
def mCaRule (x : (i : Fin 1) → Fin (mCaArities i)) : Fin 3 :=
  if (x 0).1 = 1 then 1 else if (x 0).1 = 2 then 2 else 0
/-- `mCaRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mCaRule : ¬ IsMixedNC Nat.zero_lt_one mCaRule :=
  not_isMixedNC_unary3 fun _ ↦ rfl
/-- `mCaRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mCaRule : IsSoftlyNestedCanalizingFun mCaRule :=
  isSoftlyNestedCanalizing_unary3 fun _ ↦ rfl
/-- `mCaRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mCaRule : IsWeaklyNestedCanalizingFun mCaRule :=
  isSoftlyNestedCanalizing_mCaRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mCaRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mCaRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mCaArities)
      (booleanizeFun mCaArities_pos mCaRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mCaRule

/-- Arity vector `[3, 3]` for `mGPX` (`mGSH_GSSG`, `mROS`). -/
abbrev mGpxArities : Fin 2 → ℕ := ![3, 3]
lemma mGpxArities_pos : ∀ i, 0 < mGpxArities i := by decide
/-- Multivalued rule for `mGPX` (`tab:MVrulesS1`):
`1: mGSH_GSSG:1 ∧ ¬mROS`, `2: mGSH_GSSG:2 ∧ ¬mROS`. -/
def mGpxRule (x : (i : Fin 2) → Fin (mGpxArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 0 then 1 else if (x 0).1 = 2 ∧ (x 1).1 = 0 then 2 else 0
/-- `mGpxRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mGpxRule : ¬ IsMixedNC Nat.zero_lt_two mGpxRule :=
  not_isMixedNC_of_fiber3 Nat.zero_lt_two (fun i ↦ ⟨0, mGpxArities_pos i⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `mGpxRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_mGpxRule : IsSoftlyNestedCanalizingFun mGpxRule :=
  isSoftlyNestedCanalizing_pair3_gate0 fun _ ↦ rfl
/-- `mGpxRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_mGpxRule : IsWeaklyNestedCanalizingFun mGpxRule :=
  isSoftlyNestedCanalizing_mGpxRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `mGpxRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mGpxRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mGpxArities)
      (booleanizeFun mGpxArities_pos mGpxRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_mGpxRule

/-- Arity vector `[3, 3]` for `cTRX` (`cTR`, `cROS`). -/
abbrev cTrxArities : Fin 2 → ℕ := ![3, 3]
lemma cTrxArities_pos : ∀ i, 0 < cTrxArities i := by decide
/-- Multivalued rule for `cTRX` (`tab:MVrulesS1`): `1: cTR ∧ cROS:1`, `2: cTR ∧ ¬cROS`. -/
def cTrxRule (x : (i : Fin 2) → Fin (cTrxArities i)) : Fin 3 :=
  if 1 ≤ (x 0).1 ∧ (x 1).1 = 1 then 1 else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 then 2 else 0
/-- `cTrxRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cTrxRule : ¬ IsMixedNC Nat.zero_lt_two cTrxRule :=
  not_isMixedNC_of_fiber3 Nat.zero_lt_two
    (fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩) 1
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `cTrxRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_cTrxRule : IsSoftlyNestedCanalizingFun cTrxRule :=
  isSoftlyNestedCanalizingFun_of_peel cTrxArities_pos 4 (by decide)
    ![0, 1, 1, 0] ![0, 0, 2, 2] ![0, 2, 0, 1] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `cTrxRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_cTrxRule : IsWeaklyNestedCanalizingFun cTrxRule :=
  isSoftlyNestedCanalizing_cTrxRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `cTrxRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cTrxRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cTrxArities)
      (booleanizeFun cTrxArities_pos cTrxRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_cTrxRule

/-- Arity vector `[3, 3]` for `cGPX` (`cGSH_GSSG`, `cROS`). -/
abbrev cGpxArities : Fin 2 → ℕ := ![3, 3]
lemma cGpxArities_pos : ∀ i, 0 < cGpxArities i := by decide
/-- Multivalued rule for `cGPX` (`tab:MVrulesS1`):
`1: cGSH_GSSG:1 ∧ ¬cROS`, `2: cGSH_GSSG:2 ∧ ¬cROS`. -/
def cGpxRule (x : (i : Fin 2) → Fin (cGpxArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 0 then 1 else if (x 0).1 = 2 ∧ (x 1).1 = 0 then 2 else 0
/-- `cGpxRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_cGpxRule : ¬ IsMixedNC Nat.zero_lt_two cGpxRule :=
  not_isMixedNC_of_fiber3 Nat.zero_lt_two (fun i ↦ ⟨0, cGpxArities_pos i⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `cGpxRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_cGpxRule : IsSoftlyNestedCanalizingFun cGpxRule :=
  isSoftlyNestedCanalizing_pair3_gate0 fun _ ↦ rfl
/-- `cGpxRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_cGpxRule : IsWeaklyNestedCanalizingFun cGpxRule :=
  isSoftlyNestedCanalizing_cGpxRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `cGpxRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_cGpxRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet cGpxArities)
      (booleanizeFun cGpxArities_pos cGpxRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_cGpxRule

/-- Arity vector `[3, 2, 2]` for `MadMed` in Section 4.1 (`Tkv`, `Sax`, `Dad`). -/
abbrev madMedTextArities : Fin 3 → ℕ := ![3, 2, 2]
lemma madMedTextArities_pos : ∀ i, 0 < madMedTextArities i := by decide
/-- Section 4.1 text formula for `MadMed`:
`1: (Tkv=1 ∨ Sax=1) ∧ Dad=0 ∧ Tkv<2`, `2: Tkv=2 ∧ Dad=0`. -/
def madMedTextRule (x : (i : Fin 3) → Fin (madMedTextArities i)) : Fin 3 :=
  if ((x 0).1 = 1 ∨ (x 1).1 = 1) ∧ (x 2).1 = 0 ∧ (x 0).1 < 2 then 1
  else if (x 0).1 = 2 ∧ (x 2).1 = 0 then 2 else 0
/-- `madMedTextRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_madMedTextRule : ¬ IsMixedNC (Nat.zero_lt_succ 2) madMedTextRule :=
  not_isMixedNC_of_fiber3 (Nat.zero_lt_succ 2) (fun i ↦ ⟨0, madMedTextArities_pos i⟩) 0
    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
/-- `madMedTextRule` is softly nested canalizing (`IsSoftlyNestedCanalizingFun`). -/
theorem isSoftlyNestedCanalizing_madMedTextRule : IsSoftlyNestedCanalizingFun madMedTextRule :=
  isSoftlyNestedCanalizingFun_of_peel madMedTextArities_pos 4 (by decide)
    ![2, 0, 0, 1] ![1, 2, 1, 1] ![0, 2, 1, 1] (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide) (fun r ↦ by fin_cases r <;> decide) (by decide)
/-- `madMedTextRule` is weakly nested canalizing (`IsWeaklyNestedCanalizingFun`). -/
theorem isWeaklyNestedCanalizing_madMedTextRule : IsWeaklyNestedCanalizingFun madMedTextRule :=
  isSoftlyNestedCanalizing_madMedTextRule.isWeaklyNestedCanalizingFun
/-- Both threshold components of the Van Ham Booleanization of `madMedTextRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_madMedTextRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet madMedTextArities)
      (booleanizeFun madMedTextArities_pos madMedTextRule a) :=
  isPartialNestedCanalizing_booleanizeFun_of_snc _ isSoftlyNestedCanalizing_madMedTextRule

end TableS1

/-! ### Table `tab:MVrulesS2`: Situation (c) Rules -/

section TableS2

/-- Arity vector `[3, 2, 2, 2]` for `mNADH_NAD` (`KrebsCycle`, `mPDH`, `FAO`, `ETC`). -/
abbrev mNadhNadArities : Fin 4 → ℕ := ![3, 2, 2, 2]
lemma mNadhNadArities_pos : ∀ i, 0 < mNadhNadArities i := by decide
/-- Multivalued rule for `mNADH_NAD` (`tab:MVrulesS2`):
`1: (KrebsCycle ∨ mPDH ∨ FAO) ∧ ETC`, `2: (KrebsCycle ∨ mPDH ∨ FAO) ∧ ¬ETC`. -/
def mNadhNadRule (x : (i : Fin 4) → Fin (mNadhNadArities i)) : Fin 3 :=
  if (1 ≤ (x 0).1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 1 then 1
  else if (1 ≤ (x 0).1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1) ∧ (x 3).1 = 0 then 2 else 0
/-- `mNadhNadRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_mNadhNadRule : ¬ IsWeaklyNestedCanalizingFun mNadhNadRule :=
  not_isWeaklyNestedCanalizing_of_orSwitch 3 0 1 (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ (fun i ↦ ⟨0, mNadhNadArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `mNadhNadRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_mNadhNadRule : ¬ IsSoftlyNestedCanalizingFun mNadhNadRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_mNadhNadRule h.isWeaklyNestedCanalizingFun
/-- `mNadhNadRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_mNadhNadRule : ¬ IsMixedNC (Nat.zero_lt_succ 3) mNadhNadRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_mNadhNadRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `mNadhNadRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_mNadhNadRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet mNadhNadArities)
      (booleanizeFun mNadhNadArities_pos mNadhNadRule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_conjDisj mNadhNadArities_pos mNadhNadRule 0 5 rfl
      ![vh 0 0, vh 1 0, vh 2 0, vh 3 0, vh 0 1] (by decide) 0 3 ![true, true, true, true, true]
      fun x ↦ ?_
    have hb1 := (x 1).2; have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.exists_fin_succ, mNadhNadRule]; split_ifs <;> simp_all <;> omega
  · refine isPartialNestedCanalizing_booleanize_conjDisj mNadhNadArities_pos mNadhNadRule 1 5 rfl
      ![vh 3 0, vh 0 0, vh 1 0, vh 2 0, vh 0 1] (by decide) 1 3 ![true, true, true, true, true]
      fun x ↦ ?_
    have hb1 := (x 1).2; have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.exists_fin_succ, mNadhNadRule]; split_ifs <;> simp_all <;> omega

/-- Arity vector `[3, 3, 2, 2]` for `KrebsCycle`
(`mCa`, `mNADH_NAD`, `AcetylCoA`, `GLUTAMINOLYSIS`). -/
abbrev krebsCycleArities : Fin 4 → ℕ := ![3, 3, 2, 2]
lemma krebsCycleArities_pos : ∀ i, 0 < krebsCycleArities i := by decide
/-- Multivalued rule for `KrebsCycle` (`tab:MVrulesS2`):
`1: ¬mCa ∧ ¬mNADH_NAD ∧ (AcetylCoA ∨ GLUTAMINOLYSIS)`,
`2: mCa ∧ ¬mNADH_NAD ∧ (AcetylCoA ∨ GLUTAMINOLYSIS)`. -/
def krebsCycleRule (x : (i : Fin 4) → Fin (krebsCycleArities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 0 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) then 1
  else if 1 ≤ (x 0).1 ∧ (x 1).1 = 0 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) then 2 else 0
/-- `krebsCycleRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_krebsCycleRule :
    ¬ IsWeaklyNestedCanalizingFun krebsCycleRule :=
  not_isWeaklyNestedCanalizing_of_orSwitch 0 2 3 (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩ (fun i ↦ ⟨0, krebsCycleArities_pos i⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `krebsCycleRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_krebsCycleRule :
    ¬ IsSoftlyNestedCanalizingFun krebsCycleRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_krebsCycleRule h.isWeaklyNestedCanalizingFun
/-- `krebsCycleRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_krebsCycleRule : ¬ IsMixedNC (Nat.zero_lt_succ 3) krebsCycleRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_krebsCycleRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `krebsCycleRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_krebsCycleRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet krebsCycleArities)
      (booleanizeFun krebsCycleArities_pos krebsCycleRule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_conjDisj krebsCycleArities_pos krebsCycleRule 0 6
      rfl ![vh 1 0, vh 2 0, vh 3 0, vh 0 0, vh 0 1, vh 1 1] (by decide) 1 2
      ![true, true, true, true, true, true] fun x ↦ ?_
    have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.exists_fin_succ, krebsCycleRule]; split_ifs <;> simp_all <;> omega
  · refine isPartialNestedCanalizing_booleanize_conjDisj krebsCycleArities_pos krebsCycleRule 1 6
      rfl ![vh 0 0, vh 1 0, vh 2 0, vh 3 0, vh 0 1, vh 1 1] (by decide) 2 2
      ![false, true, true, true, true, true] fun x ↦ ?_
    have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, krebsCycleRule]
    split_ifs <;> simp_all <;> omega

/-- Arity vector `[2, 2, 2, 2, 2]` for `IL2R` (`IL2RA`, `CGC`, `IL2RB`, `IL2`, `IL2_e`). -/
abbrev il2rArities : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
lemma il2rArities_pos : ∀ i, 0 < il2rArities i := by decide
/-- Multivalued rule for `IL2R` (`tab:MVrulesS2`):
`1: ¬IL2RA ∧ CGC ∧ IL2RB ∧ (IL2 ∨ IL2_e)`, `2: IL2RA ∧ CGC ∧ IL2RB ∧ (IL2 ∨ IL2_e)`. -/
def il2rRule (x : (i : Fin 5) → Fin (il2rArities i)) : Fin 3 :=
  if (x 0).1 = 0 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 4).1 = 1) then 1
  else if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 4).1 = 1) then 2 else 0
/-- `il2rRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_il2rRule : ¬ IsWeaklyNestedCanalizingFun il2rRule :=
  not_isWeaklyNestedCanalizing_of_orSwitch 0 3 4 (by decide) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩
    (fun i ↦ ⟨if i = 1 ∨ i = 2 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `il2rRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_il2rRule : ¬ IsSoftlyNestedCanalizingFun il2rRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_il2rRule h.isWeaklyNestedCanalizingFun
/-- `il2rRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_il2rRule : ¬ IsMixedNC (Nat.zero_lt_succ 4) il2rRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_il2rRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `il2rRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_il2rRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il2rArities)
      (booleanizeFun il2rArities_pos il2rRule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_conjDisj il2rArities_pos il2rRule 0 5 rfl
      ![vh 1 0, vh 2 0, vh 3 0, vh 4 0, vh 0 0] (by decide) 2 2 ![false, false, true, true, true]
      fun x ↦ ?_
    have hb0 := (x 0).2; have hb1 := (x 1).2; have hb2 := (x 2).2
    have hb3 := (x 3).2; have hb4 := (x 4).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, il2rRule]; split_ifs <;> simp_all <;> omega
  · refine isPartialNestedCanalizing_booleanize_conjDisj il2rArities_pos il2rRule 1 5 rfl
      ![vh 0 0, vh 1 0, vh 2 0, vh 3 0, vh 4 0] (by decide) 3 2 ![false, false, false, true, true]
      fun x ↦ ?_
    have hb0 := (x 0).2; have hb1 := (x 1).2; have hb2 := (x 2).2
    have hb3 := (x 3).2; have hb4 := (x 4).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, il2rRule]; split_ifs <;> simp_all <;> omega

/-- Arity vector `[3, 2, 2, 2]` for `IL4R` (`IL4RA`, `CGC`, `IL4`, `IL4_e`). -/
abbrev il4rArities : Fin 4 → ℕ := ![3, 2, 2, 2]
lemma il4rArities_pos : ∀ i, 0 < il4rArities i := by decide
/-- Multivalued rule for `IL4R` (`tab:MVrulesS2`):
`1: IL4RA:1 ∧ CGC ∧ (IL4 ∨ IL4_e)`, `2: IL4RA:2 ∧ CGC ∧ (IL4 ∨ IL4_e)`. -/
def il4rRule (x : (i : Fin 4) → Fin (il4rArities i)) : Fin 3 :=
  if (x 0).1 = 1 ∧ (x 1).1 = 1 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) then 1
  else if (x 0).1 = 2 ∧ (x 1).1 = 1 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1) then 2 else 0
/-- `il4rRule` is not weakly nested canalizing. -/
theorem not_isWeaklyNestedCanalizing_il4rRule : ¬ IsWeaklyNestedCanalizingFun il4rRule :=
  not_isWeaklyNestedCanalizing_of_orSwitch 0 2 3 (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
    ⟨0, by decide⟩ ⟨1, by decide⟩
    (fun i ↦ ⟨if i = 0 ∨ i = 1 then 1 else 0, by fin_cases i <;> decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
/-- `il4rRule` is not softly nested canalizing. -/
theorem not_isSoftlyNestedCanalizing_il4rRule : ¬ IsSoftlyNestedCanalizingFun il4rRule :=
  fun h ↦ not_isWeaklyNestedCanalizing_il4rRule h.isWeaklyNestedCanalizingFun
/-- `il4rRule` is not mixed-arity nested canalizing. -/
theorem not_isMixedNC_il4rRule : ¬ IsMixedNC (Nat.zero_lt_succ 3) il4rRule :=
  fun h ↦ not_isSoftlyNestedCanalizing_il4rRule (isSoftlyNestedCanalizing_of_isMixedNC h)
/-- Both threshold components of the Van Ham Booleanization of `il4rRule` are partial NC. -/
theorem isPartialNestedCanalizing_booleanize_il4rRule :
    ∀ a : Fin 2, BooleanFunction.IsPartialNestedCanalizing (admissibleSet il4rArities)
      (booleanizeFun il4rArities_pos il4rRule a) := by
  intro a; fin_cases a
  · refine isPartialNestedCanalizing_booleanize_conjDisj il4rArities_pos il4rRule 0 5 rfl
      ![vh 0 0, vh 1 0, vh 2 0, vh 3 0, vh 0 1] (by decide) 2 2 ![false, false, true, true, true]
      fun x ↦ ?_
    have hb0 := (x 0).2; have hb1 := (x 1).2; have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, il4rRule]; split_ifs <;> simp_all <;> omega
  · refine isPartialNestedCanalizing_booleanize_conjDisj il4rArities_pos il4rRule 1 5 rfl
      ![vh 0 1, vh 1 0, vh 2 0, vh 3 0, vh 0 0] (by decide) 2 2 ![false, false, true, true, true]
      fun x ↦ ?_
    have hb0 := (x 0).2; have hb1 := (x 1).2; have hb2 := (x 2).2; have hb3 := (x 3).2
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ, il4rRule]; split_ifs <;> simp_all <;> omega

end TableS2

end Papers.arxiv_2305_13766.BioRule
