module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Permutation Inversion Parity and Triangular Binomial Identities

This file provides combinatorial helpers relating permutation signs to inversion sets and inversion
counts of injective sequences `Fin n → ℕ`, together with standard triangular-number sum
identities.

## Main declarations

* `Papers.arxiv_2307_00587.colZeroPermOfList`: normalization permutation sorting an injective
  function `Fin n → ℕ`.
* `Papers.arxiv_2307_00587.invSet`, `Papers.arxiv_2307_00587.invCount`: inversion set of a
  permutation on `Fin n` and inversion count of a sequence `Fin n → ℕ`.
* `Papers.arxiv_2307_00587.sign_perm_eq_neg_one_pow_invSet`,
  `Papers.arxiv_2307_00587.sign_colZeroPermOfList`: sign-inversion parity formulas.
* `Papers.arxiv_2307_00587.sum_fin_val_eq_choose`,
  `Papers.arxiv_2307_00587.card_fin_filter_lt`,
  `Papers.arxiv_2307_00587.sum_filter_lt_eq_choose`: triangular-sum counting identities.

## Source correspondence

* Supports inversion parity calculations in `\label{coefth}` and `\label{sgneq}` of
  `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_00587

/-- The permutation of `Fin n` sending each index `r` to the rank of `f r` among the values of an
injective sequence `f : Fin n → ℕ`. -/
noncomputable def colZeroPermOfList {n : ℕ} (f : Fin n → ℕ)
    (hf : Function.Injective f) : Equiv.Perm (Fin n) :=
  let hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  Equiv.ofBijective
    (fun r ↦ ((Finset.univ.image f).orderIsoOfFin hcard).symm
      ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun r₁ r₂ h ↦ hf ?_, rfl⟩
      have h1 := congrArg (fun x ↦ (((Finset.univ.image f).orderIsoOfFin hcard x) : ℕ)) h
      simpa using h1)

/-- Evaluation formula for `colZeroPermOfList`. -/
theorem colZeroPermOfList_apply {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f)
    (r : Fin n) (hcard : (Finset.univ.image f).card = n) :
    colZeroPermOfList f hf r = ((Finset.univ.image f).orderIsoOfFin hcard).symm
      ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩ := by rfl

/-- The set of inversions `(i, j)` with `i < j` and `σ j < σ i` of a permutation `σ` of
`Fin n`. -/
def invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1

/-- Definitional unfolding of `invSet`. -/
theorem invSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    invSet σ = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1 := by rfl

/-- The number of inversions `(i, j)` with `i < j` and `f j < f i` of a sequence
`f : Fin n → ℕ`. -/
def invCount {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1).card

/-- Definitional unfolding of `invCount`. -/
theorem invCount_def {n : ℕ} (f : Fin n → ℕ) :
    invCount f =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1).card := by
  rfl

private theorem strictMono_of_adj_lt {n : ℕ} {f : Fin n → Fin n}
    (hf : ∀ (j : ℕ) (hj : j + 1 < n), f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩) : StrictMono f := by
  have hstep : ∀ (d j : ℕ) (hjd : j + d < n), f ⟨j, by omega⟩ ≤ f ⟨j + d, hjd⟩ := by
    intro d
    induction d with
    | zero => intro j hj; simp
    | succ d ih =>
      intro j hjd
      exact (ih j (by omega)).trans (hf (j + d) hjd).le
  intro a b hab
  have hbn : (b : ℕ) < n := b.2
  have hab' : (a : ℕ) < (b : ℕ) := hab
  let d : ℕ := (b : ℕ) - (a : ℕ) - 1
  have hd : (a : ℕ) + d + 1 = (b : ℕ) := by omega
  have ha : f ⟨(a : ℕ), a.2⟩ ≤ f ⟨(a : ℕ) + d, by omega⟩ := hstep d a.1 (by omega)
  have hb := hf (a.1 + d) (by omega)
  have hb_eq : (⟨(a : ℕ) + d + 1, by omega⟩ : Fin n) = b := Fin.ext hd
  rw [hb_eq] at hb
  exact (show f a ≤ f ⟨(a : ℕ) + d, by omega⟩ from ha).trans_lt hb

private theorem swap_adj_lt_iff {n : ℕ} (a b : Fin n) (hadj : (b : ℕ) = (a : ℕ) + 1)
    {u v : Fin n} (huv : u < v) (hne : (u, v) ≠ (a, b)) :
    Equiv.swap a b u < Equiv.swap a b v := by
  have huv' : (u : ℕ) < (v : ℕ) := huv
  have hne' : ¬ ((u : ℕ) = (a : ℕ) ∧ (v : ℕ) = (b : ℕ)) := fun ⟨hu, hv⟩ ↦
    hne (Prod.ext (Fin.ext hu) (Fin.ext hv))
  rw [Fin.lt_def, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

/-- The sign of a permutation `σ` of `Fin n` equals `(-1) ^ (invSet σ).card`. -/
theorem sign_perm_eq_neg_one_pow_invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (invSet σ).card := by
  suffices ∀ k : ℕ, ∀ π : Equiv.Perm (Fin n),
      (invSet π).card = k → Equiv.Perm.sign π = (-1 : ℤˣ) ^ k from
    this (invSet σ).card σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hempty : invSet π = ∅ := Finset.card_eq_zero.mp hk
      have hmono : StrictMono π := by
        intro i j hij
        have hnot : (i, j) ∉ invSet π := by rw [hempty]; exact Finset.notMem_empty _
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, hij, not_lt] at hnot
        exact lt_of_le_of_ne hnot (π.injective.ne hij.ne)
      have hπ1 : π = 1 := Equiv.ext fun i ↦ by
        have h1 := congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
          (Finset.card_univ.trans (Fintype.card_fin n)) (fun x ↦ Finset.mem_univ (π x)) hmono) i
        have h2 := congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
          (Finset.card_univ.trans (Fintype.card_fin n)) (fun x ↦ Finset.mem_univ x)
          strictMono_id) i
        exact h1.trans h2.symm
      rw [hπ1, map_one, pow_zero]
    · have hnot_mono : ¬ StrictMono π := by
        intro hmono
        obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp (hk.symm ▸ hkpos)
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        exact absurd (hmono huv.1) (not_lt.mpr huv.2.le)
      have hadj : ∃ j : ℕ, ∃ hj : j + 1 < n, π ⟨j + 1, hj⟩ < π ⟨j, by omega⟩ := by
        by_contra hno
        push Not at hno
        apply hnot_mono
        refine strictMono_of_adj_lt fun j hj ↦ ?_
        have hle := hno j hj
        exact lt_of_le_of_ne hle (π.injective.ne (by simp [Fin.ext_iff]))
      obtain ⟨j, hj, hinv_ab⟩ := hadj
      let a : Fin n := ⟨j, by omega⟩
      let b : Fin n := ⟨j + 1, hj⟩
      let τ : Equiv.Perm (Fin n) := Equiv.swap a b
      let π' : Equiv.Perm (Fin n) := π * τ
      have hab : a < b := Nat.lt_succ_self j
      have hinv_ab' : π b < π a := hinv_ab
      have hmem : (a, b) ∈ invSet π := by simp [invSet, hab, hinv_ab']
      have hcard_lt : (invSet π').card + 1 = k := by
        rw [← hk, ← Finset.card_erase_add_one hmem]
        congr 1
        refine Finset.card_bij (fun p _ ↦ (τ p.1, τ p.2)) ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          rw [invSet, Finset.mem_filter] at hp
          have hne_uv : (u, v) ≠ (a, b) := by
            rintro ⟨rfl, rfl⟩
            have h1 : π b < π a := hinv_ab
            have h2 : π a < π b := by simpa [π', τ] using hp.2.2
            omega
          have hne_tu : (τ u, τ v) ≠ (a, b) := by
            intro h
            obtain ⟨hu, hv⟩ := Prod.mk.inj h
            have hu' : u = b := by
              have h1 : τ (τ u) = τ a := congrArg τ hu
              simpa [τ] using h1
            have hv' : v = a := by
              have h2 : τ (τ v) = τ b := congrArg τ hv
              simpa [τ] using h2
            rw [hu', hv'] at hp
            exact Nat.lt_asymm hab hp.2.1
          have hlt_tuv : τ u < τ v := swap_adj_lt_iff a b rfl hp.2.1 hne_uv
          simp only [Finset.mem_erase, ne_eq, invSet, Finset.mem_filter, Finset.mem_univ,
            true_and]
          refine ⟨hne_tu, hlt_tuv, ?_⟩
          simpa [π', τ] using hp.2.2
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          exact Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
        · rintro ⟨u, v⟩ hp
          simp only [Finset.mem_erase, ne_eq, invSet, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          refine ⟨(τ u, τ v), ?_, by simp [τ]⟩
          rw [invSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, swap_adj_lt_iff a b rfl hp.2.1 hp.1, ?_⟩
          simpa [π', τ] using hp.2.2
      have hih := ih (invSet π').card (by omega) π' rfl
      have hpi : π = π' * τ := by simp [π', τ, mul_assoc]
      rw [hpi, map_mul, hih, Equiv.Perm.sign_swap hab.ne, ← hcard_lt, pow_succ]

/-- The sign of `colZeroPermOfList f hf` equals `(-1) ^ invCount f`. -/
theorem sign_colZeroPermOfList {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    Equiv.Perm.sign (colZeroPermOfList f hf) = (-1 : ℤˣ) ^ invCount f := by
  rw [sign_perm_eq_neg_one_pow_invSet, invSet_def, invCount_def]
  congr 1
  congr 1
  ext ⟨r₁, r₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  dsimp only [colZeroPermOfList]
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hlt :
      ((Finset.univ.image f).orderIsoOfFin hcard).symm
          ⟨f r₂, Finset.mem_image_of_mem f (Finset.mem_univ r₂)⟩ <
        ((Finset.univ.image f).orderIsoOfFin hcard).symm
          ⟨f r₁, Finset.mem_image_of_mem f (Finset.mem_univ r₁)⟩ ↔
        f r₂ < f r₁ :=
    ((Finset.univ.image f).orderIsoOfFin hcard).symm.lt_iff_lt
  simp

/-- Triangular-number identity $\sum_{i=0}^{p-1} i = \binom{p}{2}$. -/
theorem sum_fin_val_eq_choose (p : ℕ) :
    ∑ i : Fin p, (i : ℕ) = Nat.choose p 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Cardinality of the strict initial segment `{x : Fin n | x < a}`. -/
theorem card_fin_filter_lt {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (· < a)).card = (a : ℕ) := by
  rw [← Fintype.card_fin (a : ℕ), ← Finset.card_univ]
  refine Finset.card_bij
    (fun x hx ↦ ⟨x.1, Fin.lt_def.mp (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k _
    exact ⟨⟨k.1, Nat.lt_trans k.2 a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
      Fin.ext rfl⟩

/-- The sum over `a ∈ J` of the number of elements of `J` strictly less than `a` equals
$\binom{\lvert J \rvert}{2}$. -/
theorem sum_filter_lt_eq_choose {n : ℕ} (J : Finset (Fin n)) :
    ∑ a ∈ J, (J.filter (· < a)).card = Nat.choose J.card 2 := by
  let e := J.orderEmbOfFin rfl
  calc ∑ a ∈ J, (J.filter (· < a)).card
      = ∑ i : Fin J.card, (J.filter (· < e i)).card := by
        symm
        refine Finset.sum_bij (fun i _ ↦ e i) (fun i _ ↦ Finset.orderEmbOfFin_mem J rfl i)
          (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
        refine ⟨(J.orderIsoOfFin rfl).symm ⟨b, hb⟩, Finset.mem_univ _, ?_⟩
        simp [e, ← Finset.coe_orderIsoOfFin_apply]
    _ = ∑ i : Fin J.card, (Finset.univ.filter fun j : Fin J.card ↦ j < i).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        symm
        refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Finset.orderEmbOfFin_mem J rfl j, e.lt_iff_lt.mpr hj⟩
        · intro j₁ _ j₂ _ h; exact e.injective h
        · intro b hb
          rw [Finset.mem_filter] at hb
          let j := (J.orderIsoOfFin rfl).symm ⟨b, hb.1⟩
          have hbj : e j = b := by simp [e, j, ← Finset.coe_orderIsoOfFin_apply]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt_iff_lt.mp (hbj.symm ▸ hb.2)⟩,
            hbj⟩
    _ = ∑ i : Fin J.card, (i : ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ card_fin_filter_lt i
    _ = Nat.choose J.card 2 := sum_fin_val_eq_choose J.card

end Papers.arxiv_2307_00587
