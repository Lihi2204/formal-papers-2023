module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Papers.arxiv_2305_00722.SimDiag

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.ClassEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Conj
import TauCeti.RepresentationTheory.Irreducible

/-!
# Egyptian Fraction Bound, Landau's Equation, and the $(n + 1)!$ Lower Bound

Formalization of the Diophantine fraction bound, Landau's conjugacy-class bound, and the
$(n + 1)!$ sharpness construction from Emmanuel Breuillard's exposition of Jordan's theorem on
finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ (`arXiv:2305.00722`), proved under standard Lean
axioms:

1. **Egyptian fraction bound** (Section 4, Lemma `\ref{fraction}`, lines 421–435):
   `egyptianBound` and `egyptian_fraction_bound`, showing by induction on $k$ that if
   $1/g = \sum_{i < k} 1/q_i - b/a$ with $1 \le q_i < g$ and $k, g, a, b \ge 1$, then
   $g \le (k!\, a)^{2^k}$.
2. **Landau's conjugacy-class Egyptian fraction bound** (Section 4, Remark 1, lines 453–454):
   `egyptian_unit_sum_pow_bound`, `egyptian_unit_sum_bound`, `landau_conjugacy_class_equation`,
   and `landau_group_card_bound`, deriving $1 = \sum_{c} 1 / (|G| / |c|)$ for any finite group
   $G$ and bounding $|G| \le k^{2^{k-1}} \le (k!)^{2^k}$ in terms of the number $k$ of conjugacy
   classes.
3. **Irreducibility and sharpness lower bound $(n + 1)!$** (lines 153 and 625):
   `zeroSumCoordEquiv`, `hyperplanePermRep`, `hyperplaneLinearRep`,
   `isIrreducible_hyperplaneLinearRep`, `symmetricHyperplaneSubgroup`,
   `isIrreducible_symmetricHyperplaneSubgroup`, `normal_abelian_subgroup_perm_eq_bot`, and
   `symmetric_group_hyperplane_lower_bound`, constructing the faithful irreducible representation
   of $S_{n+1}$ on `ComplexReflectionGroup.zeroSumHyperplane` ($\sum_{i=1}^{n+1} x_i = 0$) and
   proving that for $n \ge 4$ its only normal abelian subgroup is trivial, forcing
   $J(n) \ge (n + 1)!$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00722

/-! ### 1. Breuillard's Egyptian fraction lemma (`\ref{fraction}`) -/

section EgyptianFraction

/-- Breuillard's explicit upper bound `(k! * a) ^ (2 ^ k)` for solutions `g` of the Diophantine
equation `1 / g = ∑_{i < k} 1 / q i - b / a`. -/
def egyptianBound (k a : ℕ) : ℕ :=
  (k.factorial * a) ^ (2 ^ k)

/-- Definitional unfolding of `egyptianBound`. -/
theorem egyptianBound_def (k a : ℕ) :
    egyptianBound k a = (k.factorial * a) ^ (2 ^ k) :=
  rfl

@[simp]
theorem egyptianBound_one (a : ℕ) : egyptianBound 1 a = a ^ 2 := by
  simp [egyptianBound]

theorem egyptianBound_pos {k a : ℕ} (ha : 1 ≤ a) : 1 ≤ egyptianBound k a :=
  Nat.one_le_pow _ _ (Nat.mul_pos (Nat.factorial_pos k) ha)

theorem egyptianBound_mono_right (k : ℕ) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    egyptianBound k a₁ ≤ egyptianBound k a₂ :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _

/-- Inductive bound step `egyptianBound k ((k + 1) * a ^ 2) ≤ egyptianBound (k + 1) a`. -/
theorem egyptianBound_step_le (k a : ℕ) :
    egyptianBound k ((k + 1) * a ^ 2) ≤ egyptianBound (k + 1) a := by
  unfold egyptianBound
  have hfac : k.factorial * ((k + 1) * a ^ 2) = (k + 1).factorial * a ^ 2 := by
    rw [Nat.factorial_succ]; ring
  have hsq : (k + 1).factorial * a ^ 2 ≤ ((k + 1).factorial * a) ^ 2 := by
    have h1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos (k + 1)
    calc (k + 1).factorial * a ^ 2
        = (k + 1).factorial * 1 * a ^ 2 := by ring
      _ ≤ (k + 1).factorial * (k + 1).factorial * a ^ 2 := by gcongr
      _ = ((k + 1).factorial * a) ^ 2 := by ring
  calc (k.factorial * ((k + 1) * a ^ 2)) ^ (2 ^ k)
      = ((k + 1).factorial * a ^ 2) ^ (2 ^ k) := by rw [hfac]
    _ ≤ (((k + 1).factorial * a) ^ 2) ^ (2 ^ k) := Nat.pow_le_pow_left hsq _
    _ = ((k + 1).factorial * a) ^ (2 * 2 ^ k) := by rw [← pow_mul]
    _ = ((k + 1).factorial * a) ^ (2 ^ (k + 1)) := by
        rw [Nat.pow_succ, mul_comm (2 ^ k) 2]

private lemma sum_range_succ_erase_eq {k i₀ : ℕ} (hi₀ : i₀ < k + 1) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range (k + 1), f i =
      f i₀ + ∑ i ∈ Finset.range k, f (if i < i₀ then i else i + 1) := by
  let ι : ℕ → ℕ := fun i ↦ if i < i₀ then i else i + 1
  have hι_inj : Function.Injective ι := by
    intro a b hab
    dsimp only [ι] at hab
    split_ifs at hab with ha hb hb <;> omega
  have hsub : (Finset.range k).image ι ⊆ (Finset.range (k + 1)).erase i₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_erase, Finset.mem_range]
    dsimp only [ι]
    split_ifs <;> omega
  have hcard : ((Finset.range (k + 1)).erase i₀).card ≤ ((Finset.range k).image ι).card := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hi₀), Finset.card_range,
      Nat.add_sub_cancel]
  have himg : (Finset.range k).image ι = (Finset.range (k + 1)).erase i₀ :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi₀), ← himg,
    Finset.sum_image (fun a _ b _ h ↦ hι_inj h)]

/-- **Lemma 4.1 (`\ref{fraction}`)**: Suppose `k, g, a, b ≥ 1` and `q : ℕ → ℕ` satisfies
`1 ≤ q i < g` for every `i < k` together with
`1 / g = ∑_{i < k} 1 / q i - b / a`.
Then `g ≤ (k! * a) ^ (2 ^ k)`. -/
theorem egyptian_fraction_bound {k g a b : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {q : ℕ → ℕ} (hq : ∀ i < k, 1 ≤ q i ∧ q i < g)
    (heq : (1 : ℚ) / (g : ℚ) =
      (∑ i ∈ Finset.range k, (1 : ℚ) / (q i : ℚ)) - (b : ℚ) / (a : ℚ)) :
    g ≤ egyptianBound k a := by
  induction k, hk using Nat.le_induction generalizing a b q with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton] at heq
    obtain ⟨hq0_pos, _⟩ := hq 0 zero_lt_one
    have hg_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
    have hq0_qpos : (0 : ℚ) < (q 0 : ℚ) := Nat.cast_pos.mpr hq0_pos
    have h1g_pos : (0 : ℚ) < (1 : ℚ) / (g : ℚ) := one_div_pos.mpr hg_pos
    have hba_lt : (b : ℚ) / (a : ℚ) < (1 : ℚ) / (q 0 : ℚ) := by linarith
    have hbq_lt_a : (b : ℚ) * (q 0 : ℚ) < (a : ℚ) := by
      rw [div_lt_div_iff₀ ha_pos hq0_qpos, one_mul] at hba_lt
      exact hba_lt
    have hbq_nat : b * q 0 + 1 ≤ a := by
      have hnat : b * q 0 < a := by exact_mod_cast hbq_lt_a
      omega
    have hq0_le_a : q 0 ≤ a := by
      calc q 0 = 1 * q 0 := (one_mul _).symm
        _ ≤ b * q 0 := Nat.mul_le_mul_right _ hb
        _ ≤ a := by omega
    have hnum_ge_one : (1 : ℚ) ≤ (a : ℚ) - (b : ℚ) * (q 0 : ℚ) := by
      have : ((b * q 0 + 1 : ℕ) : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr hbq_nat
      push_cast at this
      linarith
    have hden_le : (q 0 : ℚ) * (a : ℚ) ≤ ((a ^ 2 : ℕ) : ℚ) := by
      have : q 0 * a ≤ a ^ 2 := by
        calc q 0 * a ≤ a * a := Nat.mul_le_mul_right _ hq0_le_a
          _ = a ^ 2 := (sq a).symm
      exact_mod_cast this
    have h1g_ge : (1 : ℚ) / ((a ^ 2 : ℕ) : ℚ) ≤ (1 : ℚ) / (g : ℚ) := by
      have hdiff : (1 : ℚ) / (q 0 : ℚ) - (b : ℚ) / (a : ℚ) =
          ((a : ℚ) - (b : ℚ) * (q 0 : ℚ)) / ((q 0 : ℚ) * (a : ℚ)) := by
        field_simp
      rw [heq, hdiff]
      calc (1 : ℚ) / ((a ^ 2 : ℕ) : ℚ)
          ≤ (1 : ℚ) / ((q 0 : ℚ) * (a : ℚ)) :=
            one_div_le_one_div_of_le (mul_pos hq0_qpos ha_pos) hden_le
        _ ≤ ((a : ℚ) - (b : ℚ) * (q 0 : ℚ)) / ((q 0 : ℚ) * (a : ℚ)) :=
            div_le_div_of_nonneg_right hnum_ge_one (mul_pos hq0_qpos ha_pos).le
    have ha2_pos : (0 : ℚ) < ((a ^ 2 : ℕ) : ℚ) := by positivity
    rw [div_le_div_iff₀ ha2_pos hg_pos, one_mul, one_mul] at h1g_ge
    rw [egyptianBound_one]
    exact_mod_cast h1g_ge
  | succ k hk ih =>
    obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ :=
      Finset.exists_max_image (Finset.range (k + 1)) q
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    have hi_max : i_max < k + 1 := Finset.mem_range.mp hi_max_mem
    obtain ⟨hqimax_pos, hqimax_lt_g⟩ := hq i_max hi_max
    let ι₁ : ℕ → ℕ := fun i ↦ if i < i_max then i else i + 1
    let q' : ℕ → ℕ := fun i ↦ q (ι₁ i)
    have hι₁_lt : ∀ i < k, ι₁ i < k + 1 := by
      intro i hi; dsimp only [ι₁]; split_ifs <;> omega
    have hq'_props : ∀ i < k, 1 ≤ q' i ∧ q' i < g := fun i hi ↦ hq (ι₁ i) (hι₁_lt i hi)
    have hq'_le_max : ∀ i < k, q' i ≤ q i_max := fun i hi ↦
      hi_max_ge (ι₁ i) (Finset.mem_range.mpr (hι₁_lt i hi))
    have hsplit₁ := sum_range_succ_erase_eq hi_max (fun i ↦ (1 : ℚ) / (q i : ℚ))
    have hg_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
    have hqimax_qpos : (0 : ℚ) < (q i_max : ℚ) := Nat.cast_pos.mpr hqimax_pos
    have h1g_lt_1qimax : (1 : ℚ) / (g : ℚ) < (1 : ℚ) / (q i_max : ℚ) :=
      one_div_lt_one_div_of_lt hqimax_qpos (Nat.cast_lt.mpr hqimax_lt_g)
    have heq' : (1 : ℚ) / (g : ℚ) =
        (1 : ℚ) / (q i_max : ℚ) + (∑ i ∈ Finset.range k, (1 : ℚ) / (q' i : ℚ)) -
          (b : ℚ) / (a : ℚ) := by
      rw [heq, hsplit₁]
    have hsum'_lt_ba : ∑ i ∈ Finset.range k, (1 : ℚ) / (q' i : ℚ) < (b : ℚ) / (a : ℚ) := by
      linarith
    obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
      Finset.exists_min_image (Finset.range k) q' ⟨0, Finset.mem_range.mpr hk⟩
    have hj₀ : j₀ < k := Finset.mem_range.mp hj₀_mem
    obtain ⟨hq'j₀_pos, _⟩ := hq'_props j₀ hj₀
    have hq'j₀_qpos : (0 : ℚ) < (q' j₀ : ℚ) := Nat.cast_pos.mpr hq'j₀_pos
    have h1q'j₀_le_sum' :
        (1 : ℚ) / (q' j₀ : ℚ) ≤ ∑ i ∈ Finset.range k, (1 : ℚ) / (q' i : ℚ) :=
      Finset.single_le_sum (f := fun i ↦ (1 : ℚ) / (q' i : ℚ))
        (fun i _ ↦ by positivity) hj₀_mem
    have h1q'j₀_lt_ba : (1 : ℚ) / (q' j₀ : ℚ) < (b : ℚ) / (a : ℚ) := by linarith
    have ha_lt_bq'j₀ : (a : ℚ) < (b : ℚ) * (q' j₀ : ℚ) := by
      rw [div_lt_div_iff₀ hq'j₀_qpos ha_pos, one_mul] at h1q'j₀_lt_ba
      exact h1q'j₀_lt_ba
    have ha_lt_nat : a < b * q' j₀ := by exact_mod_cast ha_lt_bq'j₀
    let c : ℕ := b * q' j₀ - a
    let d : ℕ := a * q' j₀
    have hc_pos : 1 ≤ c := by omega
    have hd_pos : 1 ≤ d := Nat.mul_pos ha hq'j₀_pos
    have h1qimax_le : (1 : ℚ) / (q i_max : ℚ) ≤ (1 : ℚ) / (q' j₀ : ℚ) :=
      one_div_le_one_div_of_le hq'j₀_qpos (Nat.cast_le.mpr (hq'_le_max j₀ hj₀))
    have hsum'_le : ∑ i ∈ Finset.range k, (1 : ℚ) / (q' i : ℚ) ≤
        (k : ℚ) * ((1 : ℚ) / (q' j₀ : ℚ)) := by
      calc ∑ i ∈ Finset.range k, (1 : ℚ) / (q' i : ℚ)
          ≤ ∑ _ ∈ Finset.range k, (1 : ℚ) / (q' j₀ : ℚ) :=
            Finset.sum_le_sum fun i hi ↦
              one_div_le_one_div_of_le hq'j₀_qpos (Nat.cast_le.mpr (hj₀_min i hi))
        _ = (k : ℚ) * ((1 : ℚ) / (q' j₀ : ℚ)) := by simp
    have h1g_le_k1 : (1 : ℚ) / (g : ℚ) ≤
        ((k + 1 : ℕ) : ℚ) / (q' j₀ : ℚ) - (b : ℚ) / (a : ℚ) := by
      have hcast : ((k + 1 : ℕ) : ℚ) / (q' j₀ : ℚ) =
          (1 : ℚ) / (q' j₀ : ℚ) + (k : ℚ) * ((1 : ℚ) / (q' j₀ : ℚ)) := by
        push_cast; ring
      linarith
    have h1g_pos : (0 : ℚ) < (1 : ℚ) / (g : ℚ) := one_div_pos.mpr hg_pos
    have hba_lt_k1 : (b : ℚ) / (a : ℚ) < ((k + 1 : ℕ) : ℚ) / (q' j₀ : ℚ) := by linarith
    have hbq'j₀_lt : (b : ℚ) * (q' j₀ : ℚ) < ((k + 1 : ℕ) : ℚ) * (a : ℚ) := by
      rw [div_lt_div_iff₀ ha_pos hq'j₀_qpos] at hba_lt_k1
      exact hba_lt_k1
    have hq'j₀_le_ka : q' j₀ ≤ (k + 1) * a := by
      have hnat : b * q' j₀ < (k + 1) * a := by exact_mod_cast hbq'j₀_lt
      calc q' j₀ = 1 * q' j₀ := (one_mul _).symm
        _ ≤ b * q' j₀ := Nat.mul_le_mul_right _ hb
        _ ≤ (k + 1) * a := by omega
    have hd_le : d ≤ (k + 1) * a ^ 2 := by
      calc d = a * q' j₀ := rfl
        _ ≤ a * ((k + 1) * a) := Nat.mul_le_mul_left _ hq'j₀_le_ka
        _ = (k + 1) * a ^ 2 := by ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let ι₂ : ℕ → ℕ := fun i ↦ if i < j₀ then i else i + 1
    let q'' : ℕ → ℕ := fun i ↦ if i = 0 then q i_max else q' (ι₂ (i - 1))
    have hq''_props : ∀ i < m + 1, 1 ≤ q'' i ∧ q'' i < g := by
      intro i hi
      dsimp only [q'']
      split_ifs with hi0
      · exact ⟨hqimax_pos, hqimax_lt_g⟩
      · have hι₂_lt : ι₂ (i - 1) < m + 1 := by
          dsimp only [ι₂]; split_ifs <;> omega
        exact hq'_props (ι₂ (i - 1)) hι₂_lt
    have hsplit₂ := sum_range_succ_erase_eq hj₀ (fun i ↦ (1 : ℚ) / (q' i : ℚ))
    have hsplit₃ := sum_range_succ_erase_eq (Nat.zero_lt_succ m) (fun i ↦ (1 : ℚ) / (q'' i : ℚ))
    have htail_eq :
        ∑ i ∈ Finset.range m, (1 : ℚ) / (q'' (if i < 0 then i else i + 1) : ℚ) =
          ∑ i ∈ Finset.range m, (1 : ℚ) / (q' (ι₂ i) : ℚ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [q'']
    have hsum_q'' :
        (1 : ℚ) / (q i_max : ℚ) + ∑ i ∈ Finset.range (m + 1), (1 : ℚ) / (q' i : ℚ) =
          (1 : ℚ) / (q' j₀ : ℚ) + ∑ i ∈ Finset.range (m + 1), (1 : ℚ) / (q'' i : ℚ) := by
      have h0 : q'' 0 = q i_max := rfl
      rw [hsplit₂, hsplit₃, h0, htail_eq]
      dsimp only [ι₂]
      ring
    have heq_rec : (1 : ℚ) / (g : ℚ) =
        (∑ i ∈ Finset.range (m + 1), (1 : ℚ) / (q'' i : ℚ)) - (c : ℚ) / (d : ℚ) := by
      have hcd : (c : ℚ) / (d : ℚ) = (b : ℚ) / (a : ℚ) - (1 : ℚ) / (q' j₀ : ℚ) := by
        have hc_cast : (c : ℚ) = (b : ℚ) * (q' j₀ : ℚ) - (a : ℚ) := by
          have : (c + a : ℕ) = b * q' j₀ := Nat.sub_add_cancel ha_lt_nat.le
          have hq : ((c + a : ℕ) : ℚ) = ((b * q' j₀ : ℕ) : ℚ) := congrArg Nat.cast this
          push_cast at hq
          linarith
        have hd_cast : (d : ℚ) = (a : ℚ) * (q' j₀ : ℚ) := Nat.cast_mul a (q' j₀)
        rw [hc_cast, hd_cast]
        field_simp
      linarith
    calc g ≤ egyptianBound (m + 1) d := ih hd_pos hc_pos hq''_props heq_rec
      _ ≤ egyptianBound (m + 1) ((m + 1 + 1) * a ^ 2) := egyptianBound_mono_right (m + 1) hd_le
      _ ≤ egyptianBound (m + 1 + 1) a := egyptianBound_step_le (m + 1) a

end EgyptianFraction

/-! ### 2. Remark 1: Landau's unit Egyptian fraction bound -/

section LandauRemark

private lemma one_sub_sum_rat_eq_div {q : ℕ → ℕ} :
    ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ q x) →
      ∃ N : ℤ, 1 - ∑ x ∈ S, (1 : ℚ) / (q x : ℚ) = (N : ℚ) / ∏ x ∈ S, (q x : ℚ) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, by simp⟩
  | @insert a S haS ih =>
    intro hq
    obtain ⟨N, hN⟩ := ih (fun x hx ↦ hq x (Finset.mem_insert_of_mem hx))
    have hqa_pos : (0 : ℚ) < (q a : ℚ) := Nat.cast_pos.mpr (hq a (Finset.mem_insert_self a S))
    have hP_pos : (0 : ℚ) < ∏ x ∈ S, (q x : ℚ) :=
      Finset.prod_pos fun x hx ↦ Nat.cast_pos.mpr (hq x (Finset.mem_insert_of_mem hx))
    refine ⟨N * (q a : ℤ) - ∏ x ∈ S, (q x : ℤ), ?_⟩
    rw [Finset.sum_insert haS, Finset.prod_insert haS]
    have hsub : 1 - (1 / (q a : ℚ) + ∑ x ∈ S, (1 : ℚ) / (q x : ℚ)) =
        (1 - ∑ x ∈ S, (1 : ℚ) / (q x : ℚ)) - 1 / (q a : ℚ) := by ring
    rw [hsub, hN]
    push_cast
    field_simp

private lemma exists_prefix_prod_bound {k : ℕ} {q : ℕ → ℕ} (hq : ∀ i < k, 1 ≤ q i)
    (heq : (1 : ℚ) = ∑ i ∈ Finset.range k, (1 : ℚ) / (q i : ℚ)) :
    ∀ j ≤ k, ∃ S : Finset ℕ,
      S ⊆ Finset.range k ∧ S.card = j ∧ ∏ x ∈ S, q x ≤ k ^ (2 ^ j - 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨S, hS_sub, hS_card, hS_prod⟩ := ih (Nat.le_of_succ_le hj)
    have hdiff_card : ((Finset.range k) \ S).card = k - j := by
      rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_range, hS_card]
    have hdiff_ne : ((Finset.range k) \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i_j, hi_j_mem, hi_j_min⟩ := Finset.exists_min_image ((Finset.range k) \ S) q hdiff_ne
    have hi_j_range : i_j ∈ Finset.range k := (Finset.mem_sdiff.mp hi_j_mem).1
    have hi_j_notS : i_j ∉ S := (Finset.mem_sdiff.mp hi_j_mem).2
    have hrem_eq : 1 - ∑ x ∈ S, (1 : ℚ) / (q x : ℚ) =
        ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ) := by
      have hsum_split := Finset.sum_sdiff (f := fun x ↦ (1 : ℚ) / (q x : ℚ)) hS_sub
      linarith
    obtain ⟨N, hN⟩ := one_sub_sum_rat_eq_div S
      (fun x hx ↦ hq x (Finset.mem_range.mp (hS_sub hx)))
    have hqij_pos : (0 : ℚ) < (q i_j : ℚ) :=
      Nat.cast_pos.mpr (hq i_j (Finset.mem_range.mp hi_j_range))
    have hP_pos : (0 : ℚ) < ∏ x ∈ S, (q x : ℚ) :=
      Finset.prod_pos fun x hx ↦ Nat.cast_pos.mpr (hq x (Finset.mem_range.mp (hS_sub hx)))
    have hrem_pos : (0 : ℚ) < ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ) := by
      calc (0 : ℚ) < (1 : ℚ) / (q i_j : ℚ) := one_div_pos.mpr hqij_pos
        _ ≤ ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ) :=
            Finset.single_le_sum (f := fun x ↦ (1 : ℚ) / (q x : ℚ))
              (fun x _ ↦ by positivity) hi_j_mem
    have hN_pos : (0 : ℤ) < N := by
      have hN_qpos : (0 : ℚ) < (N : ℚ) := by
        have hdiv : (0 : ℚ) < (N : ℚ) / ∏ x ∈ S, (q x : ℚ) := by linarith
        exact (div_pos_iff_of_pos_right hP_pos).mp hdiv
      exact_mod_cast hN_qpos
    have hN_ge_one : (1 : ℚ) ≤ (N : ℚ) := by
      have : (1 : ℤ) ≤ N := hN_pos
      exact_mod_cast this
    have hrem_ge : (1 : ℚ) / ∏ x ∈ S, (q x : ℚ) ≤
        ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ) := by
      rw [← hrem_eq, hN]
      exact div_le_div_of_nonneg_right hN_ge_one hP_pos.le
    have hrem_le : ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ) ≤
        ((k - j : ℕ) : ℚ) * ((1 : ℚ) / (q i_j : ℚ)) := by
      calc ∑ x ∈ (Finset.range k) \ S, (1 : ℚ) / (q x : ℚ)
          ≤ ∑ _ ∈ (Finset.range k) \ S, (1 : ℚ) / (q i_j : ℚ) :=
            Finset.sum_le_sum fun x hx ↦
              one_div_le_one_div_of_le hqij_pos (Nat.cast_le.mpr (hi_j_min x hx))
        _ = ((k - j : ℕ) : ℚ) * ((1 : ℚ) / (q i_j : ℚ)) := by
            simp [hdiff_card]
    have hqij_rat : (q i_j : ℚ) ≤ ((k - j : ℕ) : ℚ) * ∏ x ∈ S, (q x : ℚ) := by
      have hcomb : (1 : ℚ) / ∏ x ∈ S, (q x : ℚ) ≤
          ((k - j : ℕ) : ℚ) / (q i_j : ℚ) := by
        linarith [mul_one_div ((k - j : ℕ) : ℚ) (q i_j : ℚ)]
      rw [div_le_div_iff₀ hP_pos hqij_pos, one_mul] at hcomb
      exact hcomb
    have hqij_nat : q i_j ≤ (k - j) * ∏ x ∈ S, q x := by exact_mod_cast hqij_rat
    have hqij_pow : q i_j ≤ k ^ (2 ^ j) := by
      have hpow_add : 1 + (2 ^ j - 1) = 2 ^ j := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      calc q i_j ≤ (k - j) * ∏ x ∈ S, q x := hqij_nat
        _ ≤ k * k ^ (2 ^ j - 1) := Nat.mul_le_mul (Nat.sub_le k j) hS_prod
        _ = k ^ (1 + (2 ^ j - 1)) := by rw [pow_add, pow_one]
        _ = k ^ (2 ^ j) := by rw [hpow_add]
    have hexp_eq : 2 ^ j + (2 ^ j - 1) = 2 ^ (j + 1) - 1 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    refine ⟨insert i_j S, Finset.insert_subset hi_j_range hS_sub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi_j_notS, hS_card]
    · rw [Finset.prod_insert hi_j_notS]
      calc q i_j * ∏ x ∈ S, q x
          ≤ k ^ (2 ^ j) * k ^ (2 ^ j - 1) := Nat.mul_le_mul hqij_pow hS_prod
        _ = k ^ (2 ^ j + (2 ^ j - 1)) := (pow_add k _ _).symm
        _ = k ^ (2 ^ (j + 1) - 1) := by rw [hexp_eq]

/-- **Remark 1 (Landau's class-equation bound, lines 453–454)**: If `k ≥ 1`, `q i ≥ 1` for all
`i < k`, and `1 = ∑_{i < k} 1 / q i`, then `q i ≤ k ^ (2 ^ k - 1)` for every `i < k`. -/
theorem egyptian_unit_sum_pow_bound {k : ℕ} (hk : 1 ≤ k) {q : ℕ → ℕ}
    (hq : ∀ i < k, 1 ≤ q i)
    (heq : (1 : ℚ) = ∑ i ∈ Finset.range k, (1 : ℚ) / (q i : ℚ)) :
    ∀ i < k, q i ≤ k ^ (2 ^ k - 1) := by
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le (n := 0) Nat.zero_lt_one hk
  obtain ⟨S, hS_sub, hS_card, hS_prod⟩ := exists_prefix_prod_bound hq heq k (le_refl k)
  have hS_eq : S = Finset.range k :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [Finset.card_range, hS_card])
  intro i hi
  have hiS : i ∈ S := hS_eq ▸ Finset.mem_range.mpr hi
  calc q i ≤ ∏ x ∈ S, q x :=
        Finset.single_le_prod (fun x hx ↦ hq x (Finset.mem_range.mp (hS_sub hx))) hiS
    _ ≤ k ^ (2 ^ k - 1) := hS_prod

/-- **Remark 1 (Landau's class-equation bound, factorial form, lines 453–454)**: If `k ≥ 1`,
`q i ≥ 1` for all `i < k`, and `1 = ∑_{i < k} 1 / q i`, then
`q i ≤ (k!) ^ (2 ^ k) = egyptianBound k 1` for every `i < k`. -/
theorem egyptian_unit_sum_bound {k : ℕ} (hk : 1 ≤ k) {q : ℕ → ℕ}
    (hq : ∀ i < k, 1 ≤ q i)
    (heq : (1 : ℚ) = ∑ i ∈ Finset.range k, (1 : ℚ) / (q i : ℚ)) :
    ∀ i < k, q i ≤ egyptianBound k 1 := by
  intro i hi
  have hk_le_fac : k ≤ k.factorial := Nat.self_le_factorial k
  rw [egyptianBound_def, mul_one]
  calc q i ≤ k ^ (2 ^ k - 1) := egyptian_unit_sum_pow_bound hk hq heq i hi
    _ ≤ k ^ (2 ^ k) := Nat.pow_le_pow_right hk (Nat.sub_le _ _)
    _ ≤ k.factorial ^ (2 ^ k) := Nat.pow_le_pow_left hk_le_fac _

/-- **Remark 1 (Landau's conjugacy-class equation, lines 453–454)**: For any finite group `G`,
letting `k = Fintype.card (ConjClasses G)` and `q c = Fintype.card G / Fintype.card c.carrier`,
we have `1 ≤ k`, `1 ≤ q c` and `q c ∣ Fintype.card G` for every conjugacy class `c`, and
`1 = ∑ c : ConjClasses G, 1 / q c`. -/
theorem landau_conjugacy_class_equation {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] [∀ c : ConjClasses G, Fintype c.carrier] :
    1 ≤ Fintype.card (ConjClasses G) ∧
      (∀ c : ConjClasses G,
        1 ≤ Fintype.card G / Fintype.card c.carrier ∧
          Fintype.card G / Fintype.card c.carrier ∣ Fintype.card G) ∧
      (1 : ℚ) = ∑ c : ConjClasses G,
        (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) := by
  have hk : 1 ≤ Fintype.card (ConjClasses G) := by
    have : Nonempty (ConjClasses G) := ⟨ConjClasses.mk (1 : G)⟩
    exact Fintype.card_pos
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hc_dvd : ∀ c : ConjClasses G, Fintype.card c.carrier ∣ Fintype.card G := by
    intro c
    simpa only [Nat.card_eq_fintype_card] using ConjClasses.card_carrier_dvd_card c
  have hc_pos : ∀ c : ConjClasses G, 0 < Fintype.card c.carrier := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    exact Fintype.card_pos_iff.mpr ⟨⟨g, ConjClasses.mem_carrier_mk⟩⟩
  have hq : ∀ c : ConjClasses G,
      1 ≤ Fintype.card G / Fintype.card c.carrier ∧
        Fintype.card G / Fintype.card c.carrier ∣ Fintype.card G := by
    intro c
    have hle : Fintype.card c.carrier ≤ Fintype.card G := Nat.le_of_dvd hG_pos (hc_dvd c)
    exact ⟨Nat.div_pos hle (hc_pos c), Nat.div_dvd_of_dvd (hc_dvd c)⟩
  have heq : (1 : ℚ) = ∑ c : ConjClasses G,
      (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) := by
    have hterm : ∀ c : ConjClasses G,
        (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) =
          (Fintype.card c.carrier : ℚ) / (Fintype.card G : ℚ) := by
      intro c
      have hmul : Fintype.card c.carrier * (Fintype.card G / Fintype.card c.carrier) =
          Fintype.card G := Nat.mul_div_cancel' (hc_dvd c)
      have hmul_q : (Fintype.card c.carrier : ℚ) *
          ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) = (Fintype.card G : ℚ) := by
        exact_mod_cast hmul
      have hq_ne : ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq c).1)
      have hG_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
      rw [div_eq_div_iff hq_ne hG_ne, one_mul]
      exact hmul_q.symm
    have hsum_card :
        (∑ c : ConjClasses G, (Fintype.card c.carrier : ℚ)) = (Fintype.card G : ℚ) := by
      have hnat : ∑ c : ConjClasses G, Fintype.card c.carrier = Fintype.card G := by
        simpa only [Set.toFinset_card] using sum_conjClasses_card_eq_card G
      exact_mod_cast hnat
    have hG_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
    calc (1 : ℚ) = (Fintype.card G : ℚ) / (Fintype.card G : ℚ) := (div_self hG_ne).symm
      _ = (∑ c : ConjClasses G, (Fintype.card c.carrier : ℚ)) / (Fintype.card G : ℚ) := by
          rw [hsum_card]
      _ = ∑ c : ConjClasses G, (Fintype.card c.carrier : ℚ) / (Fintype.card G : ℚ) :=
          Finset.sum_div _ _ _
      _ = ∑ c : ConjClasses G,
            (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) :=
          Finset.sum_congr rfl fun c _ ↦ (hterm c).symm
  exact ⟨hk, hq, heq⟩

/-- **Remark 1 (Landau's group-order bound, lines 453–454)**: For any finite group `G` with
`k = Fintype.card (ConjClasses G)` conjugacy classes, applying `egyptian_unit_sum_pow_bound` and
`egyptian_unit_sum_bound` to the singleton conjugacy class of `1 : G` yields
`|G| ≤ k ^ (2 ^ k - 1) ≤ (k!) ^ (2 ^ k) = egyptianBound k 1`. -/
theorem landau_group_card_bound {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] :
    Fintype.card G ≤ Fintype.card (ConjClasses G) ^ (2 ^ Fintype.card (ConjClasses G) - 1) ∧
      Fintype.card G ≤ egyptianBound (Fintype.card (ConjClasses G)) 1 := by
  classical
  let k := Fintype.card (ConjClasses G)
  obtain ⟨hk, hq, heq⟩ := landau_conjugacy_class_equation (G := G)
  let e : Fin k ≃ ConjClasses G := (Fintype.equivFin (ConjClasses G)).symm
  let q : ℕ → ℕ := fun i ↦
    if h : i < k then Fintype.card G / Fintype.card (e ⟨i, h⟩).carrier else 1
  have hq_pos : ∀ i < k, 1 ≤ q i := by
    intro i hi
    dsimp only [q]
    rw [dite_eq_left hi]
    exact (hq (e ⟨i, hi⟩)).1
  have heq_range : (1 : ℚ) = ∑ i ∈ Finset.range k, (1 : ℚ) / (q i : ℚ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (1 : ℚ) / (q i : ℚ))]
    calc (1 : ℚ)
        = ∑ c : ConjClasses G,
            (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ) := heq
      _ = ∑ i : Fin k, (1 : ℚ) / (q i.1 : ℚ) := by
          refine (Fintype.sum_equiv e (fun i : Fin k ↦ (1 : ℚ) / (q i.1 : ℚ))
            (fun c : ConjClasses G ↦
              (1 : ℚ) / ((Fintype.card G / Fintype.card c.carrier : ℕ) : ℚ)) fun i ↦ ?_).symm
          dsimp only [q]
          rw [dite_eq_left i.2]
  let j₀ : Fin k := e.symm (ConjClasses.mk (1 : G))
  have hcard_one : Fintype.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have hnc : ((ConjClasses.mk (1 : G)).carrier).ncard = 1 :=
      ConjClasses.ncard_carrier_mk_of_mem_center (Submonoid.one_mem (Submonoid.center G))
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hnc
  have hq_j₀ : q j₀.1 = Fintype.card G := by
    dsimp only [q]
    rw [dite_eq_left j₀.2]
    have hej : e ⟨j₀.1, j₀.2⟩ = ConjClasses.mk (1 : G) := by
      simp [j₀]
    rw [hej, hcard_one, Nat.div_one]
  refine ⟨?_, ?_⟩
  · simpa only [hq_j₀] using egyptian_unit_sum_pow_bound hk hq_pos heq_range j₀.1 j₀.2
  · simpa only [hq_j₀] using egyptian_unit_sum_bound hk hq_pos heq_range j₀.1 j₀.2

end LandauRemark

/-! ### 3. Sharpness: the `(n + 1)!` symmetric-group hyperplane lower bound -/

section SymmetricHyperplane

/-- Explicit coordinate isomorphism
`ComplexReflectionGroup.zeroSumHyperplane K (Fin (n + 1)) ≃ₗ[K] (Fin n → K)` corresponding to
the basis `e_i - e_n` (`i : Fin n`). -/
def zeroSumCoordEquiv (n : ℕ) (K : Type*) [Ring K] :
    ComplexReflectionGroup.zeroSumHyperplane K (Fin (n + 1)) ≃ₗ[K] (Fin n → K) where
  toFun x i := x.1 i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun t : Fin (n + 1) ↦ if h : t.1 < n then v ⟨t.1, h⟩ else - ∑ i : Fin n, v i, by
      rw [ComplexReflectionGroup.mem_zeroSumHyperplane_iff, Fin.sum_univ_castSucc]
      have hlast :
          (if h : (Fin.last n : Fin (n + 1)).1 < n then v ⟨(Fin.last n : Fin (n + 1)).1, h⟩
            else - ∑ j : Fin n, v j) = - ∑ j : Fin n, v j := by
        split_ifs with h
        · exact (Nat.lt_irrefl n h).elim
        · rfl
      rw [hlast]
      simp⟩
  left_inv x := by
    ext t
    by_cases ht : t.1 < n
    · simp [ht]
    · have ht_eq : t = Fin.last n := Fin.ext (by change t.1 = n; omega)
      subst ht_eq
      have hx : ∑ s : Fin (n + 1), x.1 s = 0 :=
        ComplexReflectionGroup.mem_zeroSumHyperplane_iff.mp x.2
      rw [Fin.sum_univ_castSucc] at hx
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact (eq_neg_of_add_eq_zero_right hx).symm
  right_inv v := by
    ext i
    simp [i.2]

@[simp]
theorem zeroSumCoordEquiv_apply (n : ℕ) (K : Type*) [Ring K]
    (x : ComplexReflectionGroup.zeroSumHyperplane K (Fin (n + 1))) (i : Fin n) :
    zeroSumCoordEquiv n K x i = x.1 i.castSucc :=
  rfl

/-- The `n`-dimensional standard representation `Equiv.Perm (Fin (n + 1)) →* GL (Fin n) K`
obtained by conjugating `ComplexReflectionGroup.permZeroSumLinearEquiv` with
`zeroSumCoordEquiv n K`. -/
def hyperplanePermRep (n : ℕ) (K : Type*) [Field K] :
    Equiv.Perm (Fin (n + 1)) →* GL (Fin n) K where
  toFun σ :=
    (Matrix.GeneralLinearGroup.toLin).symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        ((zeroSumCoordEquiv n K).symm.trans
          ((ComplexReflectionGroup.permZeroSumLinearEquiv (R := K) (ι := Fin (n + 1)) σ).trans
            (zeroSumCoordEquiv n K))))
  map_one' := by
    apply Matrix.GeneralLinearGroup.toLin.injective
    simp only [MulEquiv.apply_symm_apply, map_one]
    apply Units.ext
    apply LinearMap.ext
    intro v
    simp [LinearEquiv.trans_apply]
  map_mul' σ₁ σ₂ := by
    apply Matrix.GeneralLinearGroup.toLin.injective
    simp only [MulEquiv.apply_symm_apply, map_mul]
    apply Units.ext
    apply LinearMap.ext
    intro v
    simp [LinearEquiv.trans_apply]

/-- Definitional unfolding of `hyperplanePermRep`. -/
theorem hyperplanePermRep_def (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin (n + 1))) :
    hyperplanePermRep n K σ =
      (Matrix.GeneralLinearGroup.toLin).symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv
          ((zeroSumCoordEquiv n K).symm.trans
            ((ComplexReflectionGroup.permZeroSumLinearEquiv (R := K) (ι := Fin (n + 1)) σ).trans
              (zeroSumCoordEquiv n K)))) :=
  rfl

@[simp]
theorem toLin_hyperplanePermRep (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.GeneralLinearGroup.toLin (hyperplanePermRep n K σ) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv
        ((zeroSumCoordEquiv n K).symm.trans
          ((ComplexReflectionGroup.permZeroSumLinearEquiv (R := K) (ι := Fin (n + 1)) σ).trans
            (zeroSumCoordEquiv n K))) := by
  rw [hyperplanePermRep_def, MulEquiv.apply_symm_apply]

/-- The `K`-linear representation of `Equiv.Perm (Fin (n + 1))` on `Fin n → K` induced by
`hyperplanePermRep n K`. -/
def hyperplaneLinearRep (n : ℕ) (K : Type*) [Field K] :
    Representation K (Equiv.Perm (Fin (n + 1))) (Fin n → K) where
  toFun σ :=
    ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := K) (hyperplanePermRep n K σ) :
      LinearMap.GeneralLinearGroup K (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin n → K))
  map_one' := by simp
  map_mul' _ _ := by simp

/-- Definitional unfolding of `hyperplaneLinearRep`. -/
theorem hyperplaneLinearRep_def (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin (n + 1))) :
    hyperplaneLinearRep n K σ =
      ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := K) (hyperplanePermRep n K σ) :
        LinearMap.GeneralLinearGroup K (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin n → K)) :=
  rfl

@[simp]
theorem hyperplaneLinearRep_apply (n : ℕ) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin (n + 1))) (v : Fin n → K) :
    hyperplaneLinearRep n K σ v =
      Matrix.mulVec
        ((hyperplanePermRep n K σ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) v := by
  rw [hyperplaneLinearRep_def]
  simpa [Matrix.mulVecLin_apply] using
    Matrix.GeneralLinearGroup.toLin_apply (hyperplanePermRep n K σ) v

/-- Intertwining property of `zeroSumCoordEquiv n K` between
`ComplexReflectionGroup.permZeroSumRepresentation` and `hyperplaneLinearRep n K`. -/
theorem zeroSumCoordEquiv_permZeroSumRepresentation (n : ℕ) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin (n + 1)))
    (v : ComplexReflectionGroup.zeroSumHyperplane K (Fin (n + 1))) :
    zeroSumCoordEquiv n K
        (ComplexReflectionGroup.permZeroSumRepresentation K (Fin (n + 1)) σ v) =
      hyperplaneLinearRep n K σ (zeroSumCoordEquiv n K v) := by
  rw [hyperplaneLinearRep_def, toLin_hyperplanePermRep]
  simp [ComplexReflectionGroup.permZeroSumRepresentation_apply, LinearEquiv.trans_apply]

/-- **Introduction (line 153)**: for `n ≥ 1` and any field `K` with `((n + 1 : ℕ) : K) ≠ 0`, the
standard representation `hyperplaneLinearRep n K` of `S_{n+1}` on the `n`-dimensional zero-sum
hyperplane is irreducible. -/
theorem isIrreducible_hyperplaneLinearRep (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K]
    (hchar : ((n + 1 : ℕ) : K) ≠ 0) :
    (hyperplaneLinearRep n K).IsIrreducible := by
  have hcard2 : 2 ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    omega
  have hchar' : (Fintype.card (Fin (n + 1)) : K) ≠ 0 := by
    rwa [Fintype.card_fin]
  exact Representation.isIrreducible_of_linearEquiv (zeroSumCoordEquiv n K)
    (zeroSumCoordEquiv_permZeroSumRepresentation n K)
    (ComplexReflectionGroup.isIrreducible_permZeroSumRepresentation hcard2 hchar')

/-- Over any field `K` with `2 ≠ 0` (in particular `K = ℂ`), `hyperplanePermRep n K` is
injective. -/
theorem hyperplanePermRep_injective (n : ℕ) (K : Type*) [Field K] [NeZero (2 : K)] :
    Function.Injective (hyperplanePermRep n K) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  have hlin : LinearMap.GeneralLinearGroup.ofLinearEquiv
      ((zeroSumCoordEquiv n K).symm.trans
        ((ComplexReflectionGroup.permZeroSumLinearEquiv (R := K) (ι := Fin (n + 1)) σ).trans
          (zeroSumCoordEquiv n K))) = 1 := by
    have h1 := congrArg (Matrix.GeneralLinearGroup.toLin (R := K) (n := Fin n)) hσ
    rwa [toLin_hyperplanePermRep, map_one] at h1
  by_contra hσ_ne
  have hinv_ne : σ⁻¹ ≠ 1 := inv_ne_one.mpr hσ_ne
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), σ⁻¹ t ≠ t := by
    by_contra hall; push Not at hall; exact hinv_ne (Equiv.ext hall)
  let s : Fin (n + 1) := σ⁻¹ t
  have hst : s ≠ t := ht
  let x : ComplexReflectionGroup.zeroSumHyperplane K (Fin (n + 1)) :=
    ⟨Pi.single t (1 : K) - Pi.single s (1 : K), by
      rw [ComplexReflectionGroup.mem_zeroSumHyperplane_iff]
      simp [Finset.sum_sub_distrib]⟩
  have hfix_x :
      ComplexReflectionGroup.permZeroSumLinearEquiv (R := K) (ι := Fin (n + 1)) σ x = x := by
    apply (zeroSumCoordEquiv n K).injective
    have happ := DFunLike.congr_fun (congrArg LinearMap.GeneralLinearGroup.toLinearEquiv hlin)
      (zeroSumCoordEquiv n K x)
    simpa [LinearEquiv.trans_apply] using happ
  have hval := congrFun (congrArg Subtype.val hfix_x) t
  rw [ComplexReflectionGroup.coe_permZeroSumLinearEquiv_apply,
    ComplexReflectionGroup.permLinearEquiv_apply] at hval
  change x.1 s = x.1 t at hval
  have hxs : x.1 s = -1 := by simp [x, hst]
  have hxt : x.1 t = 1 := by simp [x, hst.symm]
  rw [hxs, hxt] at hval
  have h2 : (2 : K) = 0 := by linear_combination -hval
  exact NeZero.ne (2 : K) h2

/-- The image of `Equiv.Perm (Fin (n + 1))` inside `GL (Fin n) ℂ` acting on the zero-sum
hyperplane. -/
noncomputable def symmetricHyperplaneSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℂ) :=
  (hyperplanePermRep n ℂ).range

/-- Definitional unfolding of `symmetricHyperplaneSubgroup`. -/
theorem symmetricHyperplaneSubgroup_def (n : ℕ) :
    symmetricHyperplaneSubgroup n = (hyperplanePermRep n ℂ).range :=
  rfl

/-- **Introduction (line 153)**: for `n ≥ 1`, the tautological linear representation of
`symmetricHyperplaneSubgroup n` on `Fin n → ℂ` (via `Matrix.GeneralLinearGroup.toLin` and
`LinearMap.GeneralLinearGroup.generalLinearEquiv`) is irreducible. -/
theorem isIrreducible_symmetricHyperplaneSubgroup (n : ℕ) (hn : 1 ≤ n) :
    ((symmetricHyperplaneSubgroup n).map
      ((Matrix.GeneralLinearGroup.toLin (R := ℂ) (n := Fin n)).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ
          (Fin n → ℂ))).toMonoidHom).linearRepresentation.IsIrreducible := by
  let toLinEquiv : GL (Fin n) ℂ ≃* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
    (Matrix.GeneralLinearGroup.toLin (R := ℂ) (n := Fin n)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ))
  let H₁ : Subgroup (ComplexReflectionGroup.zeroSumHyperplane ℂ (Fin (n + 1)) ≃ₗ[ℂ]
      ComplexReflectionGroup.zeroSumHyperplane ℂ (Fin (n + 1))) :=
    (ComplexReflectionGroup.permZeroSumLinearEquiv (R := ℂ) (ι := Fin (n + 1))).range
  let H₂ : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
    (symmetricHyperplaneSubgroup n).map toLinEquiv.toMonoidHom
  have hcard2 : 2 ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    omega
  have hchar : (Fintype.card (Fin (n + 1)) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hH₁ : H₁.linearRepresentation.IsIrreducible :=
    ComplexReflectionGroup.isIrreducible_range_permZeroSumLinearEquiv hcard2 hchar
  have hconj_eq : ∀ σ : Equiv.Perm (Fin (n + 1)),
      toLinEquiv (hyperplanePermRep n ℂ σ) =
        (zeroSumCoordEquiv n ℂ).symm.trans
          ((ComplexReflectionGroup.permZeroSumLinearEquiv (R := ℂ)
            (ι := Fin (n + 1)) σ).trans (zeroSumCoordEquiv n ℂ)) := by
    intro σ
    dsimp only [toLinEquiv]
    rw [MulEquiv.trans_apply]
    change LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Fin n → ℂ)
        (Matrix.GeneralLinearGroup.toLin (hyperplanePermRep n ℂ σ)) = _
    rw [toLin_hyperplanePermRep]
    rfl
  let φ : H₁ ≃* H₂ :=
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨(zeroSumCoordEquiv n ℂ).symm.trans (f.trans (zeroSumCoordEquiv n ℂ)), by
          obtain ⟨σ, rfl⟩ := hf
          refine ⟨hyperplanePermRep n ℂ σ, ⟨σ, rfl⟩, ?_⟩
          rw [MulEquiv.coe_toMonoidHom]
          exact hconj_eq σ⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨(zeroSumCoordEquiv n ℂ).trans (g.trans (zeroSumCoordEquiv n ℂ).symm), by
          rcases hg with ⟨m, ⟨σ, rfl⟩, rfl⟩
          refine ⟨σ, ?_⟩
          rw [MulEquiv.coe_toMonoidHom, hconj_eq σ]
          exact LinearEquiv.ext fun v ↦ by simp [LinearEquiv.trans_apply]⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (LinearEquiv.ext fun v ↦ by
        simp [LinearEquiv.trans_apply])
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (LinearEquiv.ext fun v ↦ by
        simp [LinearEquiv.trans_apply])
      map_mul' := fun ⟨f₁, _⟩ ⟨f₂, _⟩ ↦ Subtype.ext (LinearEquiv.ext fun v ↦ by
        simp [LinearEquiv.trans_apply]) }
  have hirr_comp :
      Representation.IsIrreducible (H₂.linearRepresentation.comp φ.toMonoidHom) := by
    refine Representation.isIrreducible_of_linearEquiv (zeroSumCoordEquiv n ℂ) ?_ hH₁
    intro ⟨f, _⟩ v
    simp [φ, LinearEquiv.trans_apply]
  exact (φ.isIrreducible_comp_equiv_iff H₂.linearRepresentation).mp hirr_comp

/-- Group isomorphism `Equiv.Perm (Fin (n + 1)) ≃* symmetricHyperplaneSubgroup n`. -/
noncomputable def permMulEquivSymmetricHyperplane (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃* symmetricHyperplaneSubgroup n :=
  MonoidHom.ofInjective (hyperplanePermRep_injective n ℂ)

/-- `symmetricHyperplaneSubgroup n` is finite of cardinality `(n + 1)!`. -/
theorem card_symmetricHyperplaneSubgroup (n : ℕ) :
    Nat.card (symmetricHyperplaneSubgroup n) = (n + 1).factorial := by
  calc Nat.card (symmetricHyperplaneSubgroup n)
      = Nat.card (Equiv.Perm (Fin (n + 1))) :=
        Nat.card_congr (permMulEquivSymmetricHyperplane n).toEquiv.symm
    _ = Fintype.card (Equiv.Perm (Fin (n + 1))) := Nat.card_eq_fintype_card
    _ = (n + 1).factorial := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma perm_apply_apply_eq_of_normal_abelian {α : Type*} [Fintype α]
    (hcard : 5 ≤ Fintype.card α) (A : Subgroup (Equiv.Perm α)) [hA : A.Normal]
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {σ : Equiv.Perm α} (hσ : σ ∈ A) (x : α) :
    σ (σ x) = x := by
  classical
  by_contra hne
  let y : α := σ x
  let z : α := σ y
  have hxy : x ≠ y := fun h ↦ hne (by simp [y, ← h])
  have hxz : x ≠ z := Ne.symm hne
  have hyz : y ≠ z := fun h ↦ hxy (σ.injective h)
  have hsub_card : ({x, y, z} : Finset α).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hex_u : (Finset.univ \ ({x, y, z} : Finset α)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset α) ⊆ {x, y, z} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := (Finset.card_le_card hsub).trans hsub_card
    rw [Finset.card_univ] at this
    omega
  obtain ⟨u, hu⟩ := hex_u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hu
  obtain ⟨hux, huy, huz⟩ := hu
  let τ : Equiv.Perm α := Equiv.swap z u
  let σ' : Equiv.Perm α := τ * σ * τ⁻¹
  have hσ' : σ' ∈ A := hA.conj_mem σ hσ τ
  have hcc := congrFun (congrArg DFunLike.coe (hcomm σ hσ σ' hσ')) x
  have hτx : τ x = x := Equiv.swap_apply_of_ne_of_ne hxz (Ne.symm hux)
  have hτy : τ y = y := Equiv.swap_apply_of_ne_of_ne hyz (Ne.symm huy)
  have hτz : τ z = u := Equiv.swap_apply_left z u
  have hτ_inv : τ⁻¹ = τ := Equiv.swap_inv z u
  have hlhs : (σ * σ') x = z := by
    calc (σ * σ') x = σ (τ (σ (τ⁻¹ x))) := rfl
      _ = σ (τ (σ x)) := by rw [hτ_inv, hτx]
      _ = σ (τ y) := rfl
      _ = σ y := by rw [hτy]
      _ = z := rfl
  have hrhs : (σ' * σ) x = u := by
    calc (σ' * σ) x = τ (σ (τ⁻¹ (σ x))) := rfl
      _ = τ (σ (τ y)) := by rw [hτ_inv]
      _ = τ (σ y) := by rw [hτy]
      _ = τ z := rfl
      _ = u := hτz
  rw [hlhs, hrhs] at hcc
  exact huz hcc.symm

/-- For any finite type `α` of cardinality at least `5` (in particular `Fin (n + 1)` for `n ≥ 4`),
the only normal abelian subgroup of `Equiv.Perm α` is `⊥`. -/
theorem normal_abelian_subgroup_perm_eq_bot {α : Type*} [Fintype α]
    (hcard : 5 ≤ Fintype.card α) (A : Subgroup (Equiv.Perm α)) [hA : A.Normal]
    [IsMulCommutative A] : A = ⊥ := by
  classical
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b := fun a ha b hb ↦
    congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨a, ha⟩ : A) ⟨b, hb⟩)
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  by_contra hσ_ne
  obtain ⟨x, hx⟩ : ∃ x : α, σ x ≠ x := by
    by_contra hall; push Not at hall; exact hσ_ne (Equiv.ext hall)
  let y : α := σ x
  have hxy : x ≠ y := hx.symm
  have hσy : σ y = x := perm_apply_apply_eq_of_normal_abelian hcard A hcomm hσ x
  have hex_u : (Finset.univ \ ({x, y} : Finset α)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset α) ⊆ {x, y} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have h2 : ({x, y} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have := (Finset.card_le_card hsub).trans h2
    rw [Finset.card_univ] at this
    omega
  obtain ⟨u, hu⟩ := hex_u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hu
  obtain ⟨hux, huy⟩ := hu
  let τ₁ : Equiv.Perm α := Equiv.swap y u
  let σ₁ : Equiv.Perm α := τ₁ * σ * τ₁⁻¹
  have hσ₁ : σ₁ ∈ A := hA.conj_mem σ hσ τ₁
  let ρ : Equiv.Perm α := σ * σ₁
  have hρ : ρ ∈ A := A.mul_mem hσ hσ₁
  have hτ₁_inv : τ₁⁻¹ = τ₁ := Equiv.swap_inv y u
  have hτ₁x : τ₁ x = x := Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hux)
  by_cases hσu : σ u = u
  · have hρx : ρ x = u := by
      calc ρ x = σ (τ₁ (σ (τ₁⁻¹ x))) := rfl
        _ = σ (τ₁ (σ x)) := by rw [hτ₁_inv, hτ₁x]
        _ = σ (τ₁ y) := rfl
        _ = σ u := by rw [Equiv.swap_apply_left]
        _ = u := hσu
    have hρu : ρ u = y := by
      calc ρ u = σ (τ₁ (σ (τ₁⁻¹ u))) := rfl
        _ = σ (τ₁ (σ y)) := by rw [hτ₁_inv, Equiv.swap_apply_right]
        _ = σ (τ₁ x) := by rw [hσy]
        _ = σ x := by rw [hτ₁x]
        _ = y := rfl
    have hρ_inv := perm_apply_apply_eq_of_normal_abelian hcard A hcomm hρ x
    rw [hρx, hρu] at hρ_inv
    exact hxy hρ_inv.symm
  · let w : α := σ u
    have hwu : w ≠ u := hσu
    have hwx : w ≠ x := fun h ↦ huy (σ.injective (h.trans hσy.symm))
    have hwy : w ≠ y := fun h ↦ hux (σ.injective h)
    have hσw : σ w = u := perm_apply_apply_eq_of_normal_abelian hcard A hcomm hσ u
    have hex_v : (Finset.univ \ ({x, y, u, w} : Finset α)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset α) ⊆ {x, y, u, w} :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have h4 : ({x, y, u, w} : Finset α).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      have := (Finset.card_le_card hsub).trans h4
      rw [Finset.card_univ] at this
      omega
    obtain ⟨v, hv⟩ := hex_v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hv
    obtain ⟨hvx, hvy, hvu, hvw⟩ := hv
    have hσv_ne : σ v ≠ y ∧ σ v ≠ u := by
      refine ⟨fun h ↦ hvx (σ.injective h), fun h ↦ hvw (σ.injective (h.trans hσw.symm))⟩
    have hρv : ρ v = v := by
      calc ρ v = σ (τ₁ (σ (τ₁⁻¹ v))) := rfl
        _ = σ (τ₁ (σ v)) := by rw [hτ₁_inv, Equiv.swap_apply_of_ne_of_ne hvy hvu]
        _ = σ (σ v) := by rw [Equiv.swap_apply_of_ne_of_ne hσv_ne.1 hσv_ne.2]
        _ = v := perm_apply_apply_eq_of_normal_abelian hcard A hcomm hσ v
    have hρx : ρ x = w := by
      calc ρ x = σ (τ₁ (σ (τ₁⁻¹ x))) := rfl
        _ = σ (τ₁ (σ x)) := by rw [hτ₁_inv, hτ₁x]
        _ = σ (τ₁ y) := rfl
        _ = σ u := by rw [Equiv.swap_apply_left]
        _ = w := rfl
    have hρw : ρ w = x := by
      calc ρ w = σ (τ₁ (σ (τ₁⁻¹ w))) := rfl
        _ = σ (τ₁ (σ w)) := by rw [hτ₁_inv, Equiv.swap_apply_of_ne_of_ne hwy hwu]
        _ = σ (τ₁ u) := by rw [hσw]
        _ = σ y := by rw [Equiv.swap_apply_right]
        _ = x := hσy
    let τ₂ : Equiv.Perm α := Equiv.swap w v
    let ρ' : Equiv.Perm α := τ₂ * ρ * τ₂⁻¹
    have hρ' : ρ' ∈ A := hA.conj_mem ρ hρ τ₂
    let ψ : Equiv.Perm α := ρ * ρ'
    have hψ : ψ ∈ A := A.mul_mem hρ hρ'
    have hτ₂_inv : τ₂⁻¹ = τ₂ := Equiv.swap_inv w v
    have hψx : ψ x = v := by
      calc ψ x = ρ (τ₂ (ρ (τ₂⁻¹ x))) := rfl
        _ = ρ (τ₂ (ρ x)) := by
            rw [hτ₂_inv, Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hvx)]
        _ = ρ (τ₂ w) := by rw [hρx]
        _ = ρ v := by rw [Equiv.swap_apply_left]
        _ = v := hρv
    have hψv : ψ v = w := by
      calc ψ v = ρ (τ₂ (ρ (τ₂⁻¹ v))) := rfl
        _ = ρ (τ₂ (ρ w)) := by rw [hτ₂_inv, Equiv.swap_apply_right]
        _ = ρ (τ₂ x) := by rw [hρw]
        _ = ρ x := by rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hwx) (Ne.symm hvx)]
        _ = w := hρx
    have hψ_inv := perm_apply_apply_eq_of_normal_abelian hcard A hcomm hψ x
    rw [hψx, hψv] at hψ_inv
    exact hwx hψ_inv

/-- For `n ≥ 4`, the only normal abelian subgroup of `symmetricHyperplaneSubgroup n` is `⊥`. -/
theorem normal_abelian_subgroup_symmetricHyperplane_eq_bot {n : ℕ} (hn : 4 ≤ n)
    (A : Subgroup (symmetricHyperplaneSubgroup n)) [A.Normal] [IsMulCommutative A] :
    A = ⊥ := by
  let e := permMulEquivSymmetricHyperplane n
  let B : Subgroup (Equiv.Perm (Fin (n + 1))) := A.comap e.toMonoidHom
  have hB_norm : B.Normal := Subgroup.Normal.comap ‹A.Normal› e.toMonoidHom
  have hB_comm : IsMulCommutative B := by
    refine ⟨⟨fun a b ↦ Subtype.ext (e.injective ?_)⟩⟩
    have hc := IsMulCommutative.is_comm.comm (⟨e a.1, a.2⟩ : A) ⟨e b.1, b.2⟩
    simpa [map_mul] using congrArg Subtype.val hc
  have hcard : 5 ≤ Fintype.card (Fin (n + 1)) := by simp; omega
  have hB_bot : B = ⊥ := normal_abelian_subgroup_perm_eq_bot hcard B
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨σ, rfl⟩ := e.surjective g
  have hσB : σ ∈ B := hg
  rw [hB_bot, Subgroup.mem_bot] at hσB
  simp [hσB]

/-- For `n ≥ 4`, any normal abelian subgroup `A ≤ symmetricHyperplaneSubgroup n` has relative
index `(n + 1)!`. -/
theorem symmetric_group_hyperplane_relIndex_eq {n : ℕ} (hn : 4 ≤ n)
    (A : Subgroup (GL (Fin n) ℂ))
    (hA_norm : (A.subgroupOf (symmetricHyperplaneSubgroup n)).Normal)
    [IsMulCommutative A] :
    A.relIndex (symmetricHyperplaneSubgroup n) = (n + 1).factorial := by
  let A' : Subgroup (symmetricHyperplaneSubgroup n) := A.subgroupOf (symmetricHyperplaneSubgroup n)
  have hA'_comm : IsMulCommutative A' := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have hcomm_A : (⟨a.1.1, a.2⟩ : A) * ⟨b.1.1, b.2⟩ = ⟨b.1.1, b.2⟩ * ⟨a.1.1, a.2⟩ :=
      IsMulCommutative.is_comm.comm _ _
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → GL (Fin n) ℂ) hcomm_A))
  have hA'_bot : A' = ⊥ := normal_abelian_subgroup_symmetricHyperplane_eq_bot hn A'
  rw [Subgroup.relIndex]
  change A'.index = (n + 1).factorial
  rw [hA'_bot, Subgroup.index_bot, card_symmetricHyperplaneSubgroup]

/-- **Sharpness / Lower bound `(n + 1)!` (lines 153 and 625)**: For `n ≥ 4`, any valid Jordan
constant `J` bounding `[G : A]` for a normal abelian subgroup `A` of every finite subgroup
`G ≤ GL (Fin n) ℂ` must satisfy `(n + 1)! ≤ J`. -/
theorem symmetric_group_hyperplane_lower_bound {n J : ℕ} (hn : 4 ≤ n)
    (hJ : ∀ (G : Subgroup (GL (Fin n) ℂ)) [Finite G],
      ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ J) :
    (n + 1).factorial ≤ J := by
  have : Finite (symmetricHyperplaneSubgroup n) :=
    Finite.of_equiv (Equiv.Perm (Fin (n + 1))) (permMulEquivSymmetricHyperplane n).toEquiv
  obtain ⟨A, hA_norm, hA_comm, hA_idx⟩ := hJ (symmetricHyperplaneSubgroup n)
  have hA_bot : A = ⊥ := normal_abelian_subgroup_symmetricHyperplane_eq_bot hn A
  calc (n + 1).factorial
      = Nat.card (symmetricHyperplaneSubgroup n) := (card_symmetricHyperplaneSubgroup n).symm
    _ = (⊥ : Subgroup (symmetricHyperplaneSubgroup n)).index := Subgroup.index_bot.symm
    _ = A.index := by rw [hA_bot]
    _ ≤ J := hA_idx

end SymmetricHyperplane

end Papers.arxiv_2305_00722
