module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09878.RepresentationLemmas

import Mathlib.Algebra.BigOperators.Fin

/-!
# Inductive Coefficient-Set Extension Step for Unique Linear-Form Representations

Inductive extension of the base-$b$ coefficient set $\Lambda_b$ across a block of length
$U_h V_h$ for Sándor Z. Kiss and Csaba Sándor, *"Unique representations of integers by linear
forms"* ([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)):

1. General single-step extension `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_one_step` valid
   for all stages $h \ge 0$ (unifying the initial $h = 0$ power-of-$b$ block argument and the
   general $h \ge 1$ step): if $(\Lambda, A)$ satisfies `IsUniqueFinsuppRep`, agrees below
   $M_0 = b^{w U_h V_h}$ with $\Lambda_b(u_1, v_1, \dots, u_h, v_h, w)$ and
   $A_b(u_1, v_1, \dots, u_h, v_h)$, and satisfies $M_0 \in \Lambda$, then agreement extends to
   $M_1 = b^{(w + 1) U_h V_h}$ with $\Lambda_b(u_1, v_1, \dots, u_h, v_h, w + 1)$ and the
   unchanged digit set $A_b(u_1, v_1, \dots, u_h, v_h)$, while $M_1 \in A \cup \Lambda$ and
   $M_1 \notin A \cap \Lambda$.
2. Multi-step iteration `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_one_iter` propagating
   agreement from $b^{U_h V_h}$ up to $b^{(w + 1) U_h V_h}$ whenever $b^{q U_h V_h} \in \Lambda$
   for all $1 \le q \le w$.
3. Finite-tuple formulation `Papers.arxiv_2303_09878.claim_one` matching the paper's statement on
   `Set.range lam` and closed intervals `Set.Iic (b ^ ... - 1)` under
   `∀ n, linearRepCount A lam n = 1`.

## Main declarations

* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_one_step`: single-step coefficient-set
  extension and next-threshold dichotomy under `IsUniqueFinsuppRep`.
* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.claim_one_iter`: iterated multi-step
  coefficient-set extension across $1 \le q \le w$.
* `Papers.arxiv_2303_09878.claim_one`: finite linear-form formulation of the coefficient-set
  extension step on `Set.Iic (b ^ ... - 1)`.

## Source correspondence

Corresponds to Section 2 (`main.tex`, lines 304–335, 392–407, and 444–529) of `arXiv:2303.09878`:
* Base stage $h = 0$ coefficient step (`main.tex`, lines 304–335) and general stage $h \ge 1$
  step and proof (`main.tex`, lines 392–407 and 444–529): `IsUniqueFinsuppRep.claim_one_step`,
  `IsUniqueFinsuppRep.claim_one_iter`, `claim_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_09878

/-! ### 1. Arithmetic and mixed-radix helper lemmas -/

private lemma partialProd_le_of_le {u : ℕ → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hu : ∀ r < k₂, 1 ≤ u r) : partialProd u k₁ ≤ partialProd u k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [partialProd_succ]
    exact le_trans (ih fun r hr ↦ hu r (Nat.lt_succ_of_lt hr))
      (Nat.le_mul_of_pos_right _ (hu m (Nat.lt_succ_self m)))

private lemma one_le_update_of_lt_succ {u : ℕ → ℕ} {h w' : ℕ} (hw' : 1 ≤ w')
    (hu : ∀ r < h, 1 ≤ u r) : ∀ r < h + 1, 1 ≤ Function.update u h w' r := by
  intro r hr
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · simpa only [Function.update_of_ne (Nat.ne_of_lt hlt)] using hu r hlt
  · simpa only [Function.update_self] using hw'

private lemma partialProd_update_succ_mul (u v : ℕ → ℕ) (h w' : ℕ) :
    partialProd (Function.update u h w') (h + 1) * partialProd v h =
      w' * (partialProd u h * partialProd v h) := by
  rw [partialProd_update_succ]; ring

private lemma one_lt_pow_of_pos {b k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) : 1 < b ^ k :=
  pow_zero b ▸ Nat.pow_lt_pow_right hb hk

private lemma coeffSetFin_update_succ_inter_Iio {b h w : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hw : 1 ≤ w) (hu : ∀ r < h, 1 ≤ u r) (hv : ∀ r < h, 1 ≤ v r) :
    coeffSetFin b (Function.update u h (w + 1)) v (h + 1) ∩
        Set.Iio (b ^ (w * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h w) v (h + 1) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx_lt⟩
    rw [Set.mem_Iio] at hx_lt
    obtain ⟨s, hs, rfl⟩ := mem_coeffSetFin_iff.mp hx
    have hs_lt : s < w * (partialProd u h * partialProd v h) := by
      by_contra hge
      exact absurd hx_lt (not_lt.mpr (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
    obtain ⟨i, hi, rfl⟩ := mem_exponentSFin_iff.mp hs
    have hlast_le : i (Fin.last h) * (partialProd u h * partialProd v h) ≤
        ∑ r : Fin (h + 1),
          i r * (partialProd (Function.update u h (w + 1)) r * partialProd v r) := by
      simpa only [Fin.val_last, partialProd_update_self] using Finset.single_le_sum
        (f := fun r : Fin (h + 1) ↦
          i r * (partialProd (Function.update u h (w + 1)) r * partialProd v r))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last h))
    have hilast_lt : i (Fin.last h) < w := by
      by_contra hge
      have := Nat.mul_le_mul_right (partialProd u h * partialProd v h) (Nat.not_lt.mp hge)
      omega
    refine mem_coeffSetFin_iff.mpr ⟨_, mem_exponentSFin_iff.mpr ⟨i, fun r ↦ ?_, ?_⟩, rfl⟩
    · by_cases hr : (r : ℕ) = h
      · have r_eq : r = Fin.last h := Fin.ext hr
        subst r_eq
        simpa only [Fin.val_last, Function.update_self] using hilast_lt
      · have hlt := hi r
        rw [Function.update_of_ne hr] at hlt ⊢; exact hlt
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hle : (r : ℕ) ≤ h := Nat.le_of_lt_succ r.isLt
      rw [partialProd_update_of_le hle, partialProd_update_of_le hle]
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [coeffSetFin_def] at hx ⊢
      exact Set.image_mono (exponentSFin_update_mono (Nat.le_succ w)) hx
    · rw [Set.mem_Iio, ← partialProd_update_succ_mul]
      exact lt_of_mem_coeffSetFin hb (Nat.succ_pos h) (one_le_update_of_lt_succ hw hu) hv hx

private lemma pow_mul_mem_coeffSetFin_update_succ (b : ℕ) {h w : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ r < h, 1 ≤ u r) :
    b ^ (w * (partialProd u h * partialProd v h)) ∈
      coeffSetFin b (Function.update u h (w + 1)) v (h + 1) := by
  refine mem_coeffSetFin_iff.mpr ⟨w * (partialProd u h * partialProd v h), ?_, rfl⟩
  refine mem_exponentSFin_iff.mpr ⟨Fin.snoc (fun _ : Fin h ↦ 0) w, fun r ↦ ?_, ?_⟩
  · refine Fin.lastCases
      (by simp only [Fin.snoc_last, Fin.val_last, Function.update_self, Nat.lt_succ_self])
      (fun r' ↦ ?_) r
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt r'.isLt)]
    exact hu r' r'.isLt
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, zero_mul, Finset.sum_const_zero, zero_add, Fin.snoc_last,
      Fin.val_last, partialProd_update_self]

/-! ### 2. Case analysis for the inductive step -/

private lemma claim_one_case_three {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w n : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hu : ∀ r < h, 1 ≤ u r) (hv : ∀ r < h, 1 ≤ v r)
    (hn_M₁ : n < b ^ ((w + 1) * (partialProd u h * partialProd v h)))
    (h_lt : ∀ m < n,
      (m ∈ Λ ↔ m ∈ coeffSetFin b (Function.update u h (w + 1)) v (h + 1)) ∧
      (m ∈ A ↔ m ∈ digitSetFin b u v h))
    (hnΛt : n ∈ coeffSetFin b (Function.update u h (w + 1)) v (h + 1))
    (hn_not_A : n ∉ A) (hnΛ : n ∉ Λ) : False := by
  let u' := Function.update u h (w + 1)
  have hu'1 : ∀ r < h + 1, 1 ≤ u' r := one_le_update_of_lt_succ (Nat.le_add_left 1 w) hu
  have hAt_eq : digitSetFin b u' v h = digitSetFin b u v h :=
    digitSetFin_congr (fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) (w + 1) u)
      (fun _ _ ↦ rfl)
  have hn_lt_pow : n < b ^ (partialProd u' (h + 1) * partialProd v ((h + 1) - 1)) := by
    dsimp only [u']
    simpa only [Nat.add_sub_cancel, partialProd_update_succ_mul] using hn_M₁
  obtain ⟨f, -, hf_uniq⟩ := existsUnique_finsupp_coeffSetFin_digitSetFin_pred hb
    (Nat.le_add_left 1 h) hu'1 (by simpa only [Nat.add_sub_cancel] using hv) hn_lt_pow
  obtain ⟨g, ⟨hg_supp, hg_val, hg_sum⟩, -⟩ := (isUniqueFinsuppRep_iff.mp hRep).2.2 n
  have hg_Λt : (↑g.support : Set ℕ) ⊆ coeffSetFin b u' v (h + 1) := fun μ hμ ↦ by
    have ha_pos : 1 ≤ g μ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ)
    have hμ_le : μ ≤ n := le_trans (Nat.le_mul_of_pos_right μ ha_pos)
      (hg_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * g ν) (fun _ _ ↦ Nat.zero_le _) hμ)
    exact (h_lt μ (lt_of_le_of_ne hμ_le fun heq ↦ hnΛ (heq ▸ hg_supp hμ))).1.mp (hg_supp hμ)
  have hg_At : ∀ μ ∈ g.support, g μ ∈ digitSetFin b u' v ((h + 1) - 1) := fun μ hμ ↦ by
    have hμ_pos : 1 ≤ μ := hRep.one_le_of_mem_left (hg_supp hμ)
    have ha_le : g μ ≤ n := le_trans (Nat.le_mul_of_pos_left (g μ) hμ_pos)
      (hg_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * g ν) (fun _ _ ↦ Nat.zero_le _) hμ)
    have ha_ne : g μ ≠ n := fun heq ↦ hn_not_A (heq ▸ hg_val μ hμ)
    simpa only [Nat.add_sub_cancel, hAt_eq] using
      (h_lt (g μ) (lt_of_le_of_ne ha_le ha_ne)).2.mp (hg_val μ hμ)
  have h1_At : 1 ∈ digitSetFin b u' v ((h + 1) - 1) := by
    simp only [Nat.add_sub_cancel, hAt_eq]
    exact pow_zero b ▸ mem_digitSetFin_iff.mpr (pow_mem_digitSums hb (zero_mem_exponentTFin hv))
  have hg₁_supp : (Finsupp.single n 1).support = {n} := Finsupp.support_single n one_ne_zero
  have hg_eq_f := hf_uniq g ⟨hg_Λt, hg_At, hg_sum⟩
  have hg₁_eq_f := hf_uniq (Finsupp.single n 1) ⟨by
    rw [hg₁_supp, Finset.coe_singleton, Set.singleton_subset_iff]; exact hnΛt,
    fun μ hμ ↦ by
      rw [hg₁_supp, Finset.mem_singleton] at hμ; subst hμ
      simpa only [Finsupp.single_eq_same] using h1_At,
    by rw [Finsupp.sum, hg₁_supp, Finset.sum_singleton, Finsupp.single_eq_same, mul_one]⟩
  have hgn_zero : g n = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hnΛ (hg_supp hmem)
  have hgn_one : g n = 1 := by
    simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun (hg_eq_f.trans hg₁_eq_f.symm) n
  exact absurd (hgn_zero.symm.trans hgn_one) zero_ne_one

private lemma claim_one_case_four {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w n : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hM₀_lt : b ^ (w * (partialProd u h * partialProd v h)) < n)
    (h_lt_Λ : ∀ m < n, m ∈ Λ ↔ m ∈ coeffSetFin b (Function.update u h (w + 1)) v (h + 1))
    (hA_sub : digitSetFin b u v h ⊆ A)
    (hnΛt : n ∈ coeffSetFin b (Function.update u h (w + 1)) v (h + 1))
    (hnA : n ∈ A) : False := by
  let u' := Function.update u h (w + 1)
  let P := partialProd u h * partialProd v h
  have hu1 : ∀ r < h, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hu'1 : ∀ r < h + 1, 1 ≤ u' r := one_le_update_of_lt_succ (by omega) hu1
  obtain ⟨s, hs, rfl⟩ := mem_coeffSetFin_iff.mp hnΛt
  have hwP_lt_s : w * P < s := by
    by_contra hge
    exact absurd hM₀_lt (not_lt.mpr (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
  obtain ⟨i, hi, hs_eq⟩ := mem_exponentSFin_iff.mp hs
  have hex_pos : ∃ p : Fin h, 0 < i p.castSucc := by
    by_contra hno; push Not at hno
    have hilast : i (Fin.last h) ≤ w := by
      have hlt := hi (Fin.last h)
      simp only [Fin.val_last, Function.update_self] at hlt; omega
    have hs_le : s ≤ w * P := by
      rw [hs_eq, Fin.sum_univ_castSucc]
      have hsum0 : (∑ r : Fin h,
          i r.castSucc * (partialProd u' r.castSucc * partialProd v r.castSucc)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [Nat.le_zero.mp (hno r)]
      rw [hsum0, zero_add]
      simp only [Fin.val_last, partialProd_update_self]
      exact Nat.mul_le_mul_right P hilast
    omega
  obtain ⟨p, hp_pos⟩ := hex_pos
  let ip := i p.castSucc
  let Wp := partialProd u p * partialProd v p
  have hip_lt : ip < u p := by
    simpa only [u', Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt p.isLt)] using
      hi p.castSucc
  have hWp_pos : 0 < Wp := Nat.mul_pos
    (partialProd_pos fun r hr ↦ hu1 r (lt_trans hr p.isLt))
    (partialProd_pos fun r hr ↦ hv1 r (lt_trans hr p.isLt))
  let e₁ := (u p - ip) * Wp
  let e₂ := partialProd u ((p : ℕ) + 1) * partialProd v p
  have he₂_eq : e₂ = u p * Wp := by dsimp only [e₂, Wp]; rw [partialProd_succ]; ring
  have he₁_mem : b ^ e₁ ∈ coeffSetFin b u' v (h + 1) := by
    refine mem_coeffSetFin_iff.mpr ⟨e₁, mem_exponentSFin_iff.mpr
      ⟨fun r ↦ if r = p.castSucc then u p - ip else 0, fun r ↦ ?_, ?_⟩, rfl⟩
    · by_cases hr : r = p.castSucc
      · subst hr
        simp only [↓reduceIte, u', Fin.val_castSucc, Function.update_of_ne (Nat.ne_of_lt p.isLt)]
        omega
      · simp only [hr, ↓reduceIte]; exact hu'1 r r.isLt
    · simp only [ite_zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_castSucc]
      rw [partialProd_update_of_le (le_of_lt p.isLt)]
  have he₂_mem : b ^ e₂ ∈ digitSetFin b u v h := by
    refine mem_digitSetFin_iff.mpr (pow_mem_digitSums hb (mem_exponentTFin_iff.mpr
      ⟨fun r ↦ if r = p then 1 else 0, fun r ↦ ?_, ?_⟩))
    · have hvr : 2 ≤ v r := hv r r.isLt
      by_cases hr : r = p
      · subst hr; simp only [↓reduceIte]; omega
      · simp only [hr, ↓reduceIte]; omega
    · simp only [ite_zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]; rfl
  have he₂_lt_P : e₂ < P := by
    have hu_succ_pos : 0 < partialProd u ((p : ℕ) + 1) :=
      partialProd_pos fun r hr ↦ hu1 r (lt_of_lt_of_le hr p.isLt)
    have hv_pos : 0 < partialProd v p := partialProd_pos fun r hr ↦ hv1 r (lt_trans hr p.isLt)
    have hv_lt : partialProd v p < partialProd v ((p : ℕ) + 1) := by
      rw [partialProd_succ]
      have hvp : 2 ≤ v p := hv p p.isLt
      calc
        partialProd v p = partialProd v p * 1 := (mul_one _).symm
        _ < partialProd v p * v p := Nat.mul_lt_mul_of_pos_left (by omega) hv_pos
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv_lt hu_succ_pos)
      (Nat.mul_le_mul (partialProd_le_of_le p.isLt hu1) (partialProd_le_of_le p.isLt hv1))
  have he₂_lt_s : e₂ < s := calc
    e₂ < P := he₂_lt_P
    _ = 1 * P := (one_mul P).symm
    _ ≤ w * P := Nat.mul_le_mul_right P hw
    _ < s := hwP_lt_s
  have he₁_lt_s : e₁ < s := lt_trans
    (he₂_eq ▸ Nat.mul_lt_mul_of_pos_right (by omega : u p - ip < u p) hWp_pos) he₂_lt_s
  let c₃ : Fin (h + 1) → ℕ := Function.update i p.castSucc 0
  let e₃ : ℕ := ∑ r : Fin (h + 1), c₃ r * (partialProd u' r * partialProd v r)
  have he₃_mem : b ^ e₃ ∈ coeffSetFin b u' v (h + 1) := by
    refine mem_coeffSetFin_iff.mpr ⟨e₃, mem_exponentSFin_iff.mpr ⟨c₃, fun r ↦ ?_, rfl⟩, rfl⟩
    by_cases hr : r = p.castSucc
    · subst hr; simp only [c₃, Function.update_self]; exact hu'1 _ p.castSucc.isLt
    · simpa only [c₃, Function.update_of_ne hr] using hi r
  have hs_decomp : s = ip * Wp + e₃ := by
    rw [hs_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc)]
    have he₃_erase : e₃ = ∑ r ∈ Finset.univ.erase p.castSucc,
        i r * (partialProd u' r * partialProd v r) := by
      dsimp only [e₃]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc)]
      simp only [c₃, Function.update_self, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [he₃_erase]; simp only [Fin.val_castSucc, partialProd_update_of_le (le_of_lt p.isLt)]; rfl
  have he₃_lt_s : e₃ < s := by
    have hipW : 0 < ip * Wp := Nat.mul_pos hp_pos hWp_pos
    omega
  have hμ'_Λ : b ^ e₁ ∈ Λ := (h_lt_Λ (b ^ e₁) (Nat.pow_lt_pow_right hb he₁_lt_s)).mpr he₁_mem
  have hμ''_Λ : b ^ e₃ ∈ Λ := (h_lt_Λ (b ^ e₃) (Nat.pow_lt_pow_right hb he₃_lt_s)).mpr he₃_mem
  have hmul : b ^ e₁ * b ^ s = b ^ e₃ * b ^ e₂ := by
    rw [← pow_add, ← pow_add]; refine congrArg (b ^ ·) ?_
    calc
      e₁ + s = (u p - ip) * Wp + (ip * Wp + e₃) := by rw [hs_decomp]
      _ = (u p - ip + ip) * Wp + e₃ := by ring
      _ = u p * Wp + e₃ := by rw [Nat.sub_add_cancel (le_of_lt hip_lt)]
      _ = e₃ + e₂ := by rw [he₂_eq, add_comm]
  have heq_a : b ^ s = b ^ e₂ := (hRep.eq_of_mul_eq_mul hμ'_Λ hμ''_Λ hnA (hA_sub he₂_mem)
    (Nat.ne_of_gt (Nat.pow_pos (by omega))) (Nat.ne_of_gt (Nat.pow_pos (by omega))) hmul).2
  exact absurd heq_a (ne_of_gt (Nat.pow_lt_pow_right hb he₂_lt_s))

private lemma claim_one_core {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Λ ∩ Set.Iio (b ^ (w * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h w) v (h + 1))
    (hA_init : A ∩ Set.Iio (b ^ (w * (partialProd u h * partialProd v h))) =
      digitSetFin b u v h)
    (hpow_Λ : b ^ (w * (partialProd u h * partialProd v h)) ∈ Λ)
    (hpow_A : b ^ (w * (partialProd u h * partialProd v h)) ∉ A) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h (w + 1)) v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      digitSetFin b u v h ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∉ A ∩ Λ := by
  let u' := Function.update u h (w + 1)
  let P := partialProd u h * partialProd v h
  let M₀ := b ^ (w * P)
  let M₁ := b ^ ((w + 1) * P)
  let Λt := coeffSetFin b u' v (h + 1)
  let At := digitSetFin b u v h
  have hu1 : ∀ r < h, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hu'1 : ∀ r < h + 1, 1 ≤ u' r := one_le_update_of_lt_succ (by omega) hu1
  have hP_pos : 0 < P := Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)
  have hM₁_gt1 : 1 < M₁ := one_lt_pow_of_pos hb (Nat.mul_pos (Nat.succ_pos w) hP_pos)
  have hAt_eq : digitSetFin b u' v h = At :=
    digitSetFin_congr (fun r hr ↦ Function.update_of_ne (Nat.ne_of_lt hr) (w + 1) u)
      (fun _ _ ↦ rfl)
  have hAt_lt_M₀ : ∀ a ∈ At, a < M₀ := fun a ha ↦
    lt_of_lt_of_le (lt_of_mem_digitSetFin hb hu1 hv1 ha)
      (Nat.pow_le_pow_right (by omega) (by simpa only [one_mul] using Nat.mul_le_mul_right P hw))
  have hAt_sub_A : At ⊆ A := fun a ha ↦ (hA_init ▸ ha : a ∈ A ∩ Set.Iio M₀).1
  have hM₁_eq : b ^ (partialProd u' (h + 1) * partialProd v h) = M₁ :=
    congrArg (b ^ ·) (partialProd_update_succ_mul u v h (w + 1))
  have hle_M₀ : ∀ n ≤ M₀, (n ∈ Λ ↔ n ∈ Λt) ∧ (n ∈ A ↔ n ∈ At) := by
    intro n hn
    rcases lt_or_eq_of_le hn with hlt | rfl
    · have hΛ_low : Λt ∩ Set.Iio M₀ = coeffSetFin b (Function.update u h w) v (h + 1) :=
        coeffSetFin_update_succ_inter_Iio hb hw hu1 hv1
      refine ⟨⟨fun hnΛ ↦ ?_, fun hnΛt ↦ ?_⟩, ⟨fun hnA ↦ ?_, fun hnAt ↦ hAt_sub_A hnAt⟩⟩
      · have hmem : n ∈ Λ ∩ Set.Iio M₀ := ⟨hnΛ, hlt⟩
        rw [hΛ_init, ← hΛ_low] at hmem; exact hmem.1
      · have hmem : n ∈ Λt ∩ Set.Iio M₀ := ⟨hnΛt, hlt⟩
        rw [hΛ_low, ← hΛ_init] at hmem; exact hmem.1
      · have hmem : n ∈ A ∩ Set.Iio M₀ := ⟨hnA, hlt⟩
        rwa [hA_init] at hmem
    · exact ⟨⟨fun _ ↦ pow_mul_mem_coeffSetFin_update_succ b hu1, fun _ ↦ hpow_Λ⟩,
        ⟨fun hA ↦ (hpow_A hA).elim, fun hAt ↦ (lt_irrefl M₀ (hAt_lt_M₀ M₀ hAt)).elim⟩⟩
  have hall : ∀ n, n < M₁ → (n ∈ Λ ↔ n ∈ Λt) ∧ (n ∈ A ↔ n ∈ At) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn_M₁
      rcases le_or_gt n M₀ with hn_le | hM₀_lt
      · exact hle_M₀ n hn_le
      · have h_lt : ∀ m < n, (m ∈ Λ ↔ m ∈ Λt) ∧ (m ∈ A ↔ m ∈ At) :=
          fun m hm ↦ ih m hm (lt_trans hm hn_M₁)
        have hn_not_At : n ∉ At := fun hAt ↦ absurd (hAt_lt_M₀ n hAt) (not_lt.mpr (le_of_lt hM₀_lt))
        have hn_lt_pow : n < b ^ (partialProd u' (h + 1) * partialProd v ((h + 1) - 1)) := by
          simpa only [Nat.add_sub_cancel, hM₁_eq] using hn_M₁
        obtain ⟨f, ⟨hf_supp, hf_val, hf_sum⟩, -⟩ :=
          existsUnique_finsupp_coeffSetFin_digitSetFin_pred hb (Nat.le_add_left 1 h) hu'1
            (by simpa only [Nat.add_sub_cancel] using hv1) hn_lt_pow
        have hf_val_At : ∀ μ ∈ f.support, f μ ∈ At := fun μ hμ ↦ by
          have hmem := hf_val μ hμ; rwa [Nat.add_sub_cancel, hAt_eq] at hmem
        have hf_valid_of_not_Λt : n ∉ Λt →
            (↑f.support : Set ℕ) ⊆ Λ ∧ ∀ μ ∈ f.support, f μ ∈ A := fun hnΛt ↦
          ⟨fun μ hμ ↦ by
            have hμ_pos : 1 ≤ f μ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ)
            have hμ_le : μ ≤ n := le_trans (Nat.le_mul_of_pos_right μ hμ_pos)
              (hf_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ)
            exact (h_lt μ (lt_of_le_of_ne hμ_le fun heq ↦ hnΛt (heq ▸ hf_supp hμ))).1.mpr
              (hf_supp hμ),
            fun μ hμ ↦ hAt_sub_A (hf_val_At μ hμ)⟩
        have hn_not_A : n ∉ A := fun hnA ↦ by
          by_cases hnΛt : n ∈ Λt
          · exact claim_one_case_four hRep hb hw hu hv hM₀_lt (fun m hm ↦ (h_lt m hm).1)
              hAt_sub_A hnΛt hnA
          · obtain ⟨hf_Λ, hf_A⟩ := hf_valid_of_not_Λt hnΛt
            have hn_ne : n ≠ 0 := by omega
            have heq := hRep.eq_single_of_sum_eq_mul hf_Λ hf_A hRep.one_mem_left hnA hn_ne
              (hf_sum.trans (one_mul n).symm)
            have h1_supp : 1 ∈ f.support := by
              rw [heq, Finsupp.support_single 1 hn_ne]; exact Finset.mem_singleton_self 1
            have hf1 : f 1 = n := by
              simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun heq 1
            exact hn_not_At (hf1 ▸ hf_val_At 1 h1_supp)
        refine ⟨⟨fun hnΛ ↦ ?_, fun hnΛt ↦ ?_⟩,
          ⟨fun hA ↦ (hn_not_A hA).elim, fun hAt ↦ (hn_not_At hAt).elim⟩⟩
        · by_contra hnΛt
          obtain ⟨hf_Λ, hf_A⟩ := hf_valid_of_not_Λt hnΛt
          have heq := hRep.eq_single_of_sum_eq_mul hf_Λ hf_A hnΛ hRep.one_mem_right one_ne_zero
            (hf_sum.trans (mul_one n).symm)
          have hn_supp : n ∈ f.support := by
            rw [heq, Finsupp.support_single n one_ne_zero]; exact Finset.mem_singleton_self n
          exact hnΛt (hf_supp hn_supp)
        · by_contra hnΛ
          exact claim_one_case_three hRep hb hu1 hv1 hn_M₁ h_lt hnΛt hn_not_A hnΛ
  have hΛ_M₁ : Λ ∩ Set.Iio M₁ = Λt := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Iio]
    refine ⟨fun ⟨hnΛ, hn_lt⟩ ↦ (hall n hn_lt).1.mp hnΛ, fun hnΛt ↦ ?_⟩
    have hn_lt : n < M₁ := hM₁_eq ▸ lt_of_mem_coeffSetFin hb (Nat.le_add_left 1 h) hu'1
      (by simpa only [Nat.add_sub_cancel] using hv1) hnΛt
    exact ⟨(hall n hn_lt).1.mpr hnΛt, hn_lt⟩
  have hA_M₁ : A ∩ Set.Iio M₁ = At := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Iio]
    refine ⟨fun ⟨hnA, hn_lt⟩ ↦ (hall n hn_lt).2.mp hnA, fun hnAt ↦ ?_⟩
    have hn_lt : n < M₁ := lt_of_lt_of_le (hAt_lt_M₀ n hnAt)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right P (Nat.le_succ w)))
    exact ⟨(hall n hn_lt).2.mpr hnAt, hn_lt⟩
  have hthresh := hRep.mem_union_and_not_mem_inter_of_threshold hM₁_gt1 hΛ_M₁ hA_M₁
    fun f hf_supp hf_val ↦ by
      have hlt := finsupp_sum_lt_of_coeffSetFin_digitSetFin_pred hb (Nat.le_add_left 1 h) hu'1
        (by simpa only [Nat.add_sub_cancel] using hv1) hf_supp fun μ hμ ↦ by
          simpa only [Nat.add_sub_cancel, hAt_eq] using hf_val μ hμ
      simpa only [Nat.add_sub_cancel, hM₁_eq] using hlt
  exact ⟨hΛ_M₁, hA_M₁, hthresh.1, hthresh.2⟩

/-! ### 3. Public extension theorems -/

/-- Single-step extension of the coefficient set across a block of length $U_h V_h$ under
`IsUniqueFinsuppRep`: if `2 ≤ b`, `1 ≤ w`, `2 ≤ u r` and `2 ≤ v r` for all `r < h`, `Λ` and `A`
agree below $b^{w U_h V_h}$ with `coeffSetFin b (Function.update u h w) v (h + 1)` and
`digitSetFin b u v h`, and $b^{w U_h V_h} \in \Lambda$, then `Λ` and `A` agree below
$b^{(w + 1) U_h V_h}$ with `coeffSetFin b (Function.update u h (w + 1)) v (h + 1)` and
`digitSetFin b u v h`, while $b^{(w + 1) U_h V_h}$ belongs to `A ∪ Λ` and not to `A ∩ Λ`. -/
theorem IsUniqueFinsuppRep.claim_one_step {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h w : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b) (hw : 1 ≤ w)
    (hu : ∀ r < h, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Λ ∩ Set.Iio (b ^ (w * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h w) v (h + 1))
    (hA_init : A ∩ Set.Iio (b ^ (w * (partialProd u h * partialProd v h))) =
      digitSetFin b u v h)
    (hpow_Λ : b ^ (w * (partialProd u h * partialProd v h)) ∈ Λ) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h (w + 1)) v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      digitSetFin b u v h ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∉ A ∩ Λ := by
  have hu1 : ∀ r < h, 1 ≤ u r := fun r hr ↦ le_trans (by decide) (hu r hr)
  have hv1 : ∀ r < h, 1 ≤ v r := fun r hr ↦ le_trans (by decide) (hv r hr)
  have hM₀_gt1 : 1 < b ^ (w * (partialProd u h * partialProd v h)) :=
    one_lt_pow_of_pos hb (Nat.mul_pos hw (Nat.mul_pos (partialProd_pos hu1) (partialProd_pos hv1)))
  have hpow_A : b ^ (w * (partialProd u h * partialProd v h)) ∉ A :=
    fun hA ↦ hRep.not_mem_inter_of_one_lt hM₀_gt1 ⟨hpow_Λ, hA⟩
  exact claim_one_core hRep hb hw hu hv hΛ_init hA_init hpow_Λ hpow_A

/-- Iterated multi-step extension of the coefficient set under `IsUniqueFinsuppRep`: if `Λ` and
`A` agree below $b^{U_h V_h}$ with `coeffSetFin b (Function.update u h 1) v (h + 1)` and
`digitSetFin b u v h`, and $b^{q U_h V_h} \in \Lambda$ for every `1 ≤ q ≤ w` (with `1 ≤ w`), then
`Λ` and `A` agree below $b^{(w + 1) U_h V_h}$ with
`coeffSetFin b (Function.update u h (w + 1)) v (h + 1)` and `digitSetFin b u v h`, while
$b^{(w + 1) U_h V_h}$ belongs to `A ∪ Λ` and not to `A ∩ Λ`. -/
theorem IsUniqueFinsuppRep.claim_one_iter {Λ A : Set ℕ} (hRep : IsUniqueFinsuppRep Λ A)
    {b h : ℕ} {u v : ℕ → ℕ} (hb : 2 ≤ b)
    (hu : ∀ r < h, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ₁ : Λ ∩ Set.Iio (b ^ (partialProd u h * partialProd v h)) =
      coeffSetFin b (Function.update u h 1) v (h + 1))
    (hA₁ : A ∩ Set.Iio (b ^ (partialProd u h * partialProd v h)) =
      digitSetFin b u v h)
    {w : ℕ} (hw : 1 ≤ w)
    (hpow_Λ : ∀ q, 1 ≤ q → q ≤ w → b ^ (q * (partialProd u h * partialProd v h)) ∈ Λ) :
    Λ ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      coeffSetFin b (Function.update u h (w + 1)) v (h + 1) ∧
    A ∩ Set.Iio (b ^ ((w + 1) * (partialProd u h * partialProd v h))) =
      digitSetFin b u v h ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∈ A ∪ Λ ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∉ A ∩ Λ := by
  induction hw with
  | refl =>
    have hΛ₁' : Λ ∩ Set.Iio (b ^ (1 * (partialProd u h * partialProd v h))) =
        coeffSetFin b (Function.update u h 1) v (h + 1) := by rwa [one_mul]
    have hA₁' : A ∩ Set.Iio (b ^ (1 * (partialProd u h * partialProd v h))) =
        digitSetFin b u v h := by rwa [one_mul]
    exact hRep.claim_one_step hb le_rfl hu hv hΛ₁' hA₁' (hpow_Λ 1 le_rfl le_rfl)
  | @step k hk ih =>
    obtain ⟨hΛ_k, hA_k, -, -⟩ :=
      ih fun q hq1 hqk ↦ hpow_Λ q hq1 (Nat.le_succ_of_le hqk)
    exact hRep.claim_one_step hb (Nat.le_succ_of_le hk) hu hv hΛ_k hA_k
      (hpow_Λ (k + 1) (Nat.le_succ_of_le hk) le_rfl)

private lemma one_lt_partialProd_of_one_le {u : ℕ → ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hu : ∀ r < h, 2 ≤ u r) : 1 < partialProd u h :=
  lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (le_trans (Nat.pow_le_pow_right (by decide) hh) (two_pow_le_partialProd hu))

private lemma Iic_pred_eq_Iio_of_one_lt {M : ℕ} (hM : 1 < M) :
    Set.Iic (M - 1) = Set.Iio M := by
  ext x; simp only [Set.mem_Iic, Set.mem_Iio]; omega

/-- Finite linear-form coefficient-set extension step: for strictly increasing positive
coefficients `lam : Fin m → ℕ` with `∀ n, linearRepCount A lam n = 1`, base `2 ≤ b`, stage
`1 ≤ h`, step index `1 ≤ w`, and bounds `2 ≤ u r`, `2 ≤ v r` for `r < h`, if `Set.range lam` and
`A` agree on `Set.Iic (b ^ (w * (partialProd u h * partialProd v h)) - 1)` with
`coeffSetFin b (Function.update u h w) v (h + 1)` and `digitSetFin b u v h`, and
`b ^ (w * (partialProd u h * partialProd v h))` lies in `Set.range lam` and not in `A`, then
agreement extends to `Set.Iic (b ^ ((w + 1) * (partialProd u h * partialProd v h)) - 1)` with
`coeffSetFin b (Function.update u h (w + 1)) v (h + 1)` and `digitSetFin b u v h`, while
`b ^ ((w + 1) * (partialProd u h * partialProd v h))` belongs to `A ∪ Set.range lam` and not to
`A ∩ Set.range lam`. -/
theorem claim_one {m b h w : ℕ} {lam : Fin m → ℕ} {A : Set ℕ} {u v : ℕ → ℕ}
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_mono : StrictMono lam)
    (hR : ∀ n : ℕ, linearRepCount A lam n = 1)
    (hb : 2 ≤ b) (hh : 1 ≤ h) (hw : 1 ≤ w)
    (hu : ∀ r < h, 2 ≤ u r) (hv : ∀ r < h, 2 ≤ v r)
    (hΛ_init : Set.range lam ∩ Set.Iic (b ^ (w * (partialProd u h * partialProd v h)) - 1) =
      coeffSetFin b (Function.update u h w) v (h + 1))
    (hA_init : A ∩ Set.Iic (b ^ (w * (partialProd u h * partialProd v h)) - 1) =
      digitSetFin b u v h)
    (hpow_Λ : b ^ (w * (partialProd u h * partialProd v h)) ∈ Set.range lam)
    (hpow_A : b ^ (w * (partialProd u h * partialProd v h)) ∉ A) :
    Set.range lam ∩ Set.Iic (b ^ ((w + 1) * (partialProd u h * partialProd v h)) - 1) =
      coeffSetFin b (Function.update u h (w + 1)) v (h + 1) ∧
    A ∩ Set.Iic (b ^ ((w + 1) * (partialProd u h * partialProd v h)) - 1) =
      digitSetFin b u v h ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∈ A ∪ Set.range lam ∧
    b ^ ((w + 1) * (partialProd u h * partialProd v h)) ∉ A ∩ Set.range lam := by
  have hRep : IsUniqueFinsuppRep (Set.range lam) A :=
    (forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep hlam_pos hlam_mono).mp hR
  have hP_pos : 0 < partialProd u h * partialProd v h :=
    Nat.mul_pos (zero_lt_one.trans (one_lt_partialProd_of_one_le hh hu))
      (zero_lt_one.trans (one_lt_partialProd_of_one_le hh hv))
  have hM₀_gt1 : 1 < b ^ (w * (partialProd u h * partialProd v h)) :=
    one_lt_pow_of_pos hb (Nat.mul_pos hw hP_pos)
  have hM₁_gt1 : 1 < b ^ ((w + 1) * (partialProd u h * partialProd v h)) :=
    one_lt_pow_of_pos hb (Nat.mul_pos (Nat.succ_pos w) hP_pos)
  rw [Iic_pred_eq_Iio_of_one_lt hM₀_gt1] at hΛ_init hA_init
  rw [Iic_pred_eq_Iio_of_one_lt hM₁_gt1]
  exact claim_one_core hRep hb hw hu hv hΛ_init hA_init hpow_Λ hpow_A

end Papers.arxiv_2303_09878

end
