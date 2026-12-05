module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Model
public import Papers.arxiv_2303_05267.LogicalQubits
public import Papers.arxiv_2303_05267.SquareOperators
import Papers.arxiv_2303_05267.SquareCorollaries
import Papers.arxiv_2303_05267.Decoding
import Papers.arxiv_2303_05267.DistanceCoprime

/-!
# Equal-Dimension Distance, General Upper Bound, and Centralizer Spanning

This module completes the remaining results of Sections 3 and 4 of Zhao, Wu, and Guo
(`arXiv:2303.05267v1`), proved under standard Lean axioms:

- **Theorem 4 (`main.tex:528–535`)**: exact code distance $d = 2\alpha$ for equal-dimension
  Chamon models $\alpha_x = \alpha_y = \alpha_z = \alpha \ge 2$ (`theorem4_equal_dims_upper_bound`,
  `theorem4_equal_dims_lower_bound`, `theorem4_equal_dims_distance`), together with the boundary
  counterexample at $\alpha = 1$ (`theorem4_alpha_one_counterexample`, where $d = 1 \ne 2$).
- **General distance upper bound (`main.tex:574–577`)**:
  $d \le \min(2\beta_y\beta_z\alpha, 2\beta_y\beta_x\alpha)$ (`general_distance_upper_bound`).
- **Centralizer spanning & square-operator generation (`main.tex:310–318, 444–445`)**:
  `theorem1_centralizer_eq_closure`, `theorem2_centralizer_eq_closure`,
  `tiledSqXOp_mem_squareClosure`, and `tiledSqZOp_mem_squareClosure`.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Private arithmetic and tetrahedral-coordinate helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp only [hp, h.mp hp, ite_true]
  · simp only [hp, mt h.mpr hp, ite_false]

private lemma sum_fin_telescope_zmod2 (n : ℕ) (f : ℕ → ZMod 2) :
    (∑ k : Fin n, (f k.val + f (k.val + 1))) = f 0 + f n := by
  induction n with
  | zero => simp [zmod2_add_self]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_assoc, ← add_assoc (f m), zmod2_add_self, zero_add]

private lemma exMinus_eq_neg {αx αy αz : ℕ} : (exMinus : ChamonSite αx αy αz) = -exPlus := by
  rw [exMinus_def, exPlus_def]; ext <;> simp

private lemma eyMinus_eq_neg {αx αy αz : ℕ} : (eyMinus : ChamonSite αx αy αz) = -eyPlus := by
  rw [eyMinus_def, eyPlus_def]; ext <;> simp

private lemma ezMinus_eq_neg {αx αy αz : ℕ} : (ezMinus : ChamonSite αx αy αz) = -ezPlus := by
  rw [ezMinus_def, ezPlus_def]; ext <;> simp

private lemma sum_siteInd_filter_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (P : ChamonStabSite αx αy αz → Prop) [DecidablePred P]
    (e : ChamonSite αx αy αz) (he : siteParity e = 1) (d : ChamonData αx αy αz) :
    (∑ s ∈ Finset.univ.filter P, siteInd (s.1 + e) d) =
      if P ⟨d.1 - e, by rw [map_sub, d.2, he]; decide⟩ then 1 else 0 := by
  set s₀ : ChamonStabSite αx αy αz := ⟨d.1 - e, by rw [map_sub, d.2, he]; decide⟩
  by_cases hP : P s₀
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hP).elim), Finset.sum_eq_single s₀]
    · simp [siteInd_apply, s₀]
    · intro s _ hne
      have hne' : d.1 ≠ s.1 + e := fun heq => hne (Subtype.ext (by
        calc s.1 = (s.1 + e) - e := by abel
          _ = d.1 - e := by rw [← heq]))
      simp [siteInd_apply, hne']
    · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)).elim
  · rw [ite_eq_right_iff.mpr (fun h => (hP h).elim)]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsP : P s := (Finset.mem_filter.mp hs).2
    have hne' : d.1 ≠ s.1 + e := fun heq => hP (by
      have hss : s₀ = s := Subtype.ext (by
        calc d.1 - e = (s.1 + e) - e := by rw [heq]
          _ = s.1 := by abel)
      rwa [hss])
    simp [siteInd_apply, hne']

/-- Tetrahedral plane coordinate $u_{\sigma_y, \sigma_z}(x, y, z) = x + \sigma_y y + \sigma_z z$
in $\mathbb{Z}_{2\alpha}$ for signs $\sigma_y, \sigma_z \in \{1, -1\}$. -/
private def tetCoord {α : ℕ} (σy σz : ℤ) (p : ChamonSite α α α) : ZMod (2 * α) :=
  p.1 + (σy : ZMod (2 * α)) * p.2.1 + (σz : ZMod (2 * α)) * p.2.2

private lemma coordParity_tetCoord {α : ℕ} (σy σz : ℤ)
    (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1) (p : ChamonSite α α α) :
    coordParity (tetCoord σy σz p) = siteParity p := by
  have hmul : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (x : ZMod (2 * α)),
      coordParity ((s : ZMod (2 * α)) * x) = coordParity x := by
    rintro s (rfl | rfl) x
    · simp
    · simp [coordParity_neg]
  rw [tetCoord, coordParity_add, coordParity_add, hmul σy hσy p.2.1, hmul σz hσz p.2.2,
    siteParity_eq_coordParity, coordParity_def]

private lemma zmod_two_ne_zero {α : ℕ} (hα : 2 ≤ α) : (2 : ZMod (2 * α)) ≠ 0 := by
  have : NeZero (2 * α) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [show (2 : ZMod (2 * α)) = ((2 : ℕ) : ZMod (2 * α)) by rfl, ZMod.val_natCast,
    ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma zmod_add_alpha_distinct {α : ℕ} (hα : 2 ≤ α) (x₀ : ZMod (2 * α)) :
    x₀ ≠ x₀ + 1 ∧ x₀ ≠ x₀ + (α : ZMod (2 * α)) ∧ x₀ ≠ x₀ + (α : ZMod (2 * α)) + 1 := by
  have : NeZero (2 * α) := ⟨by omega⟩
  have hne : ∀ k : ℕ, 0 < k → k < 2 * α → (k : ZMod (2 * α)) ≠ 0 := fun k hk1 hk2 h => by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hk2] at hv; omega
  refine ⟨fun h => hne 1 (by omega) (by omega) (by linear_combination -h),
    fun h => hne α (by omega) (by omega) (by linear_combination -h),
    fun h => hne (α + 1) (by omega) (by omega) (by push_cast; linear_combination -h)⟩

private lemma symplecticPairing_stabSpace_of_comm {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {u : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)}
    (hu : u ∈ chamonStabSpace αx αy αz) (a b : ChamonData αx αy αz → ZMod 2)
    (hcomm : ∀ s, symplecticPairing (stabXVec s) (stabZVec s) a b = 0) :
    symplecticPairing u.1 u.2 a b = 0 := by
  obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hu
  have hlin : ∀ (S : Finset (ChamonStabSite αx αy αz)),
      symplecticPairing (∑ s ∈ S, stabXVec s) (∑ s ∈ S, stabZVec s) a b =
        ∑ s ∈ S, symplecticPairing (stabXVec s) (stabZVec s) a b := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [symplecticPairing_def]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Finset.sum_insert hs, ← ih]
      simp only [symplecticPairing_def, add_dotProduct]; ring
  rw [hlin]; exact Finset.sum_eq_zero fun s _ => hcomm s

/-- Ring stabilizer sum $W^X_{\sigma_y, \sigma_z}(x_0, c)$ over all stabilizer sites $s$ with
$s_x = x_0 + 1$ and $u_{\sigma_y, \sigma_z}(s) = c + 1$: its symplectic image is pure $X$,
supported on four diagonal lines on planes $u = c$ and $u = c + 2$. -/
private lemma tetRingX_mem_stabSpace {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    (x₀ c : ZMod (2 * α)) :
    (fun d : ChamonData α α α =>
      ((if d.1.1 = x₀ ∧ tetCoord σy σz d.1 = c then (1 : ZMod 2) else 0) +
       (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c then 1 else 0)) +
      ((if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0) +
       (if d.1.1 = x₀ + 2 ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0)),
     (0 : ChamonData α α α → ZMod 2)) ∈ chamonStabSpace α α α := by
  rw [mem_chamonStabSpace_iff]
  let P : ChamonStabSite α α α → Prop := fun s => s.1.1 = x₀ + 1 ∧ tetCoord σy σz s.1 = c + 1
  have h2 : (2 : ZMod (2 * α)) ≠ 0 := zmod_two_ne_zero hα
  have hyz_pair : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (d : ChamonData α α α),
      (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 - (s : ZMod (2 * α)) = c + 1
        then (1 : ZMod 2) else 0) +
      (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 + (s : ZMod (2 * α)) = c + 1
        then 1 else 0) =
      (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c then 1 else 0) +
      (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0) := by
    intro s hs d
    have h1 : ∀ a b : ZMod (2 * α), a - 1 = b + 1 ↔ a = b + 2 := fun a b =>
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h2' : ∀ a b : ZMod (2 * α), a + 1 = b + 1 ↔ a = b := fun a b =>
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, h1, h2']; ring
    · simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add, ← sub_eq_add_neg, h1, h2']
  have hshift_eq : ∀ d : ChamonData α α α,
      (if P ⟨d.1 - exPlus, by rw [map_sub, d.2, siteParity_exPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ + 2 ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0) ∧
      (if P ⟨d.1 - exMinus, by rw [map_sub, d.2, siteParity_exMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ ∧ tetCoord σy σz d.1 = c then 1 else 0) ∧
      (if P ⟨d.1 - eyPlus, by rw [map_sub, d.2, siteParity_eyPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 - (σy : ZMod (2 * α)) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - eyMinus, by rw [map_sub, d.2, siteParity_eyMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 + (σy : ZMod (2 * α)) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 - (σz : ZMod (2 * α)) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 + (σz : ZMod (2 * α)) = c + 1
          then 1 else 0) := by
    intro d
    refine ⟨ite_zmod2_congr ?_, ite_zmod2_congr ?_, ite_zmod2_congr ?_,
      ite_zmod2_congr ?_, ite_zmod2_congr ?_, ite_zmod2_congr ?_⟩
    · simp only [P, tetCoord, exPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, exMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, eyPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, eyMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, ezPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, ezMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
  refine ⟨Finset.univ.filter P, Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · simp only [Finset.sum_apply, stabXVec_apply, Finset.sum_add_distrib,
      sum_siteInd_filter_stab P exPlus siteParity_exPlus d,
      sum_siteInd_filter_stab P exMinus siteParity_exMinus d,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d]
    obtain ⟨h1, h2', h3, h4, _, _⟩ := hshift_eq d
    rw [h1, h2', h3, h4]
    have hy := hyz_pair σy hσy d
    rw [add_assoc (_ + _), hy]; ring
  · simp only [Pi.zero_apply, Finset.sum_apply, stabZVec_apply, Finset.sum_add_distrib,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      sum_siteInd_filter_stab P ezPlus siteParity_ezPlus d,
      sum_siteInd_filter_stab P ezMinus siteParity_ezMinus d]
    obtain ⟨_, _, h3, h4, h5, h6⟩ := hshift_eq d
    rw [h3, h4, h5, h6]
    have hy := hyz_pair σy hσy d
    have hz := hyz_pair σz hσz d
    rw [add_assoc, add_assoc _ _ (_ + _), hz, ← add_assoc, hy]
    set u := if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c then (1 : ZMod 2) else 0
    set v := if d.1.1 = x₀ + 1 ∧ tetCoord σy σz d.1 = c + 2 then (1 : ZMod 2) else 0
    exact (zmod2_add_self (u + v)).symm

/-- Ring stabilizer sum $W^Z_{\sigma_y, \sigma_z}(z_0, c)$ over all stabilizer sites $s$ with
$s_z = z_0 + \sigma_z$ and $u_{\sigma_y, \sigma_z}(s) = c + 1$: its symplectic image is pure $Z$,
supported on four diagonal lines on planes $u = c$ and $u = c + 2$. -/
private lemma tetRingZ_mem_stabSpace {α : ℕ} [NeZero α] (_hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    (z₀ c : ZMod (2 * α)) :
    ((0 : ChamonData α α α → ZMod 2),
     fun d : ChamonData α α α =>
      ((if d.1.2.2 = z₀ ∧ tetCoord σy σz d.1 = c then (1 : ZMod 2) else 0) +
       (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c then 1 else 0)) +
      ((if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0) +
       (if d.1.2.2 = z₀ + 2 * (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0)))
    ∈ chamonStabSpace α α α := by
  rw [mem_chamonStabSpace_iff]
  let P : ChamonStabSite α α α → Prop :=
    fun s => s.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz s.1 = c + 1
  have hxy_pair : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (d : ChamonData α α α),
      (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 - (s : ZMod (2 * α)) = c + 1
        then (1 : ZMod 2) else 0) +
      (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 + (s : ZMod (2 * α)) = c + 1
        then 1 else 0) =
      (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c then 1 else 0) +
      (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2 then 1 else 0) := by
    intro s hs d
    have h1 : ∀ a b : ZMod (2 * α), a - 1 = b + 1 ↔ a = b + 2 := fun a b =>
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h2' : ∀ a b : ZMod (2 * α), a + 1 = b + 1 ↔ a = b := fun a b =>
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, h1, h2']; ring
    · simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add, ← sub_eq_add_neg, h1, h2']
  have hshift_eq : ∀ d : ChamonData α α α,
      (if P ⟨d.1 - exPlus, by rw [map_sub, d.2, siteParity_exPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 - (1 : ℤ) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - exMinus, by rw [map_sub, d.2, siteParity_exMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 + (1 : ℤ) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - eyPlus, by rw [map_sub, d.2, siteParity_eyPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 - (σy : ZMod (2 * α)) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - eyMinus, by rw [map_sub, d.2, siteParity_eyMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 + (σy : ZMod (2 * α)) = c + 1
          then 1 else 0) ∧
      (if P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩
        then (1 : ZMod 2) else 0) +
      (if P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩
        then (1 : ZMod 2) else 0) =
        (if d.1.2.2 = z₀ ∧ tetCoord σy σz d.1 = c then 1 else 0) +
        (if d.1.2.2 = z₀ + 2 * (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2
          then 1 else 0) := by
    intro d
    refine ⟨ite_zmod2_congr ?_, ite_zmod2_congr ?_, ite_zmod2_congr ?_, ite_zmod2_congr ?_, ?_⟩
    · simp only [P, tetCoord, exPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_one]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, exMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add,
        Int.cast_one]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, eyPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · simp only [P, tetCoord, eyMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩,
        fun ⟨h1, h3⟩ => ⟨h1, by linear_combination h3⟩⟩
    · rcases hσz with rfl | rfl
      · have hp : P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩ ↔
            d.1.2.2 = z₀ + 2 * (1 : ℤ) ∧ tetCoord σy 1 d.1 = c + 2 := by
          simp only [P, tetCoord, ezPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_one]
          exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
            fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
        have hm : P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩ ↔
            d.1.2.2 = z₀ ∧ tetCoord σy 1 d.1 = c := by
          simp only [P, tetCoord, ezMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add,
            Int.cast_one]
          exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
            fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
        rw [ite_zmod2_congr hp, ite_zmod2_congr hm, add_comm]
      · have hp : P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩ ↔
            d.1.2.2 = z₀ ∧ tetCoord σy (-1) d.1 = c := by
          simp only [P, tetCoord, ezPlus_def, Prod.fst_sub, Prod.snd_sub, sub_zero,
            Int.cast_neg, Int.cast_one]
          exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
            fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
        have hm : P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩ ↔
            d.1.2.2 = z₀ + 2 * (-1 : ℤ) ∧ tetCoord σy (-1) d.1 = c + 2 := by
          simp only [P, tetCoord, ezMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add,
            Int.cast_neg, Int.cast_one]
          exact ⟨fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩,
            fun ⟨h1, h3⟩ => ⟨by linear_combination h1, by linear_combination h3⟩⟩
        rw [ite_zmod2_congr hp, ite_zmod2_congr hm]
  refine ⟨Finset.univ.filter P, Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · simp only [Pi.zero_apply, Finset.sum_apply, stabXVec_apply, Finset.sum_add_distrib,
      sum_siteInd_filter_stab P exPlus siteParity_exPlus d,
      sum_siteInd_filter_stab P exMinus siteParity_exMinus d,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d]
    obtain ⟨h1, h2', h3, h4, _⟩ := hshift_eq d
    rw [h1, h2', h3, h4]
    have hx := hxy_pair 1 (Or.inl rfl) d
    have hy := hxy_pair σy hσy d
    rw [add_assoc, add_assoc _ _ (_ + _), hy, ← add_assoc, hx]
    set u := if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c
      then (1 : ZMod 2) else 0
    set v := if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2
      then (1 : ZMod 2) else 0
    exact (zmod2_add_self (u + v)).symm
  · simp only [Finset.sum_apply, stabZVec_apply, Finset.sum_add_distrib,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      sum_siteInd_filter_stab P ezPlus siteParity_ezPlus d,
      sum_siteInd_filter_stab P ezMinus siteParity_ezMinus d]
    obtain ⟨_, _, h3, h4, h56⟩ := hshift_eq d
    rw [h3, h4, add_assoc (_ + _), h56]
    have hy := hxy_pair σy hσy d
    rw [hy]
    set a₁ := if d.1.2.2 = z₀ ∧ tetCoord σy σz d.1 = c then (1 : ZMod 2) else 0
    set a₂ := if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c
      then (1 : ZMod 2) else 0
    set a₃ := if d.1.2.2 = z₀ + (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2
      then (1 : ZMod 2) else 0
    set a₄ := if d.1.2.2 = z₀ + 2 * (σz : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + 2
      then (1 : ZMod 2) else 0
    ring

/-- Telescoping pure-$X$ stabilizer supported entirely inside the single tetrahedral plane
$u_{\sigma_y, \sigma_z}(d) = c$ and taking value `1` at $d_0$ (for $\alpha \ge 2$). -/
private lemma tetPlaneX_stab_of_ge_two {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    (d₀ : ChamonData α α α) :
    ∃ w : ChamonData α α α → ZMod 2,
      (w, (0 : ChamonData α α α → ZMod 2)) ∈ chamonStabSpace α α α ∧
      w d₀ = 1 ∧
      ∀ d : ChamonData α α α, tetCoord σy σz d.1 ≠ tetCoord σy σz d₀.1 → w d = 0 := by
  set x₀ := d₀.1.1
  set c := tetCoord σy σz d₀.1
  let f : ℕ → ChamonData α α α → ZMod 2 := fun k d =>
    (if d.1.1 = x₀ + (k : ZMod (2 * α)) ∧ tetCoord σy σz d.1 = c + (2 * k : ℕ)
      then (1 : ZMod 2) else 0) +
    (if d.1.1 = x₀ + (k : ZMod (2 * α)) + 1 ∧ tetCoord σy σz d.1 = c + (2 * k : ℕ)
      then 1 else 0)
  have hterm : ∀ k : Fin α, (f k.val + f (k.val + 1), (0 : ChamonData α α α → ZMod 2)) ∈
      chamonStabSpace α α α := fun k => by
    have h := tetRingX_mem_stabSpace hα σy σz hσy hσz
      (x₀ + (k.val : ZMod (2 * α))) (c + ((2 * k.val : ℕ) : ZMod (2 * α)))
    convert h using 1
    ext d
    · simp only [Pi.add_apply, f, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have ha : x₀ + ((k.val : ZMod (2 * α)) + 1) = x₀ + (k.val : ZMod (2 * α)) + 1 := by ring
      have hb : x₀ + (k.val : ZMod (2 * α)) + 1 + 1 = x₀ + (k.val : ZMod (2 * α)) + 2 := by ring
      have hc : c + 2 * ((k.val : ZMod (2 * α)) + 1) = c + 2 * (k.val : ZMod (2 * α)) + 2 := by ring
      rw [ha, hb, hc]
    · rfl
  have hsum_mem : (∑ k : Fin α, (f k.val + f (k.val + 1)), (0 : ChamonData α α α → ZMod 2)) ∈
      chamonStabSpace α α α := by
    have h : (∑ k : Fin α, (f k.val + f (k.val + 1), (0 : ChamonData α α α → ZMod 2))) ∈
        chamonStabSpace α α α := Submodule.sum_mem _ fun k _ => hterm k
    have heq : (∑ k : Fin α, (f k.val + f (k.val + 1)), (0 : ChamonData α α α → ZMod 2)) =
        ∑ k : Fin α, (f k.val + f (k.val + 1), (0 : ChamonData α α α → ZMod 2)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rwa [heq]
  have htele : (∑ k : Fin α, (f k.val + f (k.val + 1))) = f 0 + f α := by
    funext d; simp only [Finset.sum_apply, Pi.add_apply]
    exact sum_fin_telescope_zmod2 α (fun k => f k d)
  rw [htele] at hsum_mem
  refine ⟨f 0 + f α, hsum_mem, ?_, ?_⟩
  · have h2α : ((2 * α : ℕ) : ZMod (2 * α)) = 0 := ZMod.natCast_self (2 * α)
    obtain ⟨hne1, hne2, hne3⟩ := zmod_add_alpha_distinct hα x₀
    simp only [Pi.add_apply, f, Nat.cast_zero, mul_zero, add_zero, h2α]
    have hx₀ : d₀.1.1 = x₀ := rfl
    have hc : tetCoord σy σz d₀.1 = c := rfl
    simp [hx₀, hc, hne1, hne2, hne3]
  · intro d hne
    have h2α : (2 : ZMod (2 * α)) * (α : ZMod (2 * α)) = 0 := by
      have h := ZMod.natCast_self (2 * α); push_cast at h; exact h
    simp [Pi.add_apply, f, h2α, hne]

/-- Telescoping pure-$Z$ stabilizer supported entirely inside the single tetrahedral plane
$u_{\sigma_y, \sigma_z}(d) = c$ and taking value `1` at $d_0$ (for $\alpha \ge 2$). -/
private lemma tetPlaneZ_stab_of_ge_two {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    (d₀ : ChamonData α α α) :
    ∃ w : ChamonData α α α → ZMod 2,
      ((0 : ChamonData α α α → ZMod 2), w) ∈ chamonStabSpace α α α ∧
      w d₀ = 1 ∧
      ∀ d : ChamonData α α α, tetCoord σy σz d.1 ≠ tetCoord σy σz d₀.1 → w d = 0 := by
  set z₀ := d₀.1.2.2
  set c := tetCoord σy σz d₀.1
  set s : ZMod (2 * α) := (σz : ZMod (2 * α))
  let f : ℕ → ChamonData α α α → ZMod 2 := fun k d =>
    (if d.1.2.2 = z₀ + (k : ZMod (2 * α)) * s ∧ tetCoord σy σz d.1 = c + (2 * k : ℕ)
      then (1 : ZMod 2) else 0) +
    (if d.1.2.2 = z₀ + (k : ZMod (2 * α)) * s + s ∧ tetCoord σy σz d.1 = c + (2 * k : ℕ)
      then 1 else 0)
  have hterm : ∀ k : Fin α, ((0 : ChamonData α α α → ZMod 2), f k.val + f (k.val + 1)) ∈
      chamonStabSpace α α α := fun k => by
    have h := tetRingZ_mem_stabSpace hα σy σz hσy hσz
      (z₀ + (k.val : ZMod (2 * α)) * s) (c + ((2 * k.val : ℕ) : ZMod (2 * α)))
    convert h using 1
    ext d
    · rfl
    · simp only [Pi.add_apply, f, s, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have ha : z₀ + ((k.val : ZMod (2 * α)) + 1) * (σz : ZMod (2 * α)) =
          z₀ + (k.val : ZMod (2 * α)) * (σz : ZMod (2 * α)) + (σz : ZMod (2 * α)) := by ring
      have hb : z₀ + (k.val : ZMod (2 * α)) * (σz : ZMod (2 * α)) + (σz : ZMod (2 * α)) +
          (σz : ZMod (2 * α)) =
          z₀ + (k.val : ZMod (2 * α)) * (σz : ZMod (2 * α)) + 2 * (σz : ZMod (2 * α)) := by ring
      have hc : c + 2 * ((k.val : ZMod (2 * α)) + 1) =
          c + 2 * (k.val : ZMod (2 * α)) + 2 := by ring
      rw [ha, hb, hc]
  have hsum_mem : ((0 : ChamonData α α α → ZMod 2), ∑ k : Fin α, (f k.val + f (k.val + 1))) ∈
      chamonStabSpace α α α := by
    have h : (∑ k : Fin α, ((0 : ChamonData α α α → ZMod 2), f k.val + f (k.val + 1))) ∈
        chamonStabSpace α α α := Submodule.sum_mem _ fun k _ => hterm k
    have heq : ((0 : ChamonData α α α → ZMod 2), ∑ k : Fin α, (f k.val + f (k.val + 1))) =
        ∑ k : Fin α, ((0 : ChamonData α α α → ZMod 2), f k.val + f (k.val + 1)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rwa [heq]
  have htele : (∑ k : Fin α, (f k.val + f (k.val + 1))) = f 0 + f α := by
    funext d; simp only [Finset.sum_apply, Pi.add_apply]
    exact sum_fin_telescope_zmod2 α (fun k => f k d)
  rw [htele] at hsum_mem
  refine ⟨f 0 + f α, hsum_mem, ?_, ?_⟩
  · have h2α : ((2 * α : ℕ) : ZMod (2 * α)) = 0 := ZMod.natCast_self (2 * α)
    have hneg : ∀ y : ZMod (2 * α), z₀ ≠ z₀ + y → z₀ ≠ z₀ + (-y) := fun y hy heq => by
      have : z₀ + y = z₀ := by
        calc z₀ + y = z₀ + -y + y := by rw [← heq]
          _ = z₀ := by ring
      exact hy this.symm
    obtain ⟨hne1, hne2, hne3⟩ := zmod_add_alpha_distinct hα z₀
    have hz1 : z₀ ≠ z₀ + s := by
      rcases hσz with rfl | rfl
      · simpa [s] using hne1
      · simpa [s] using hneg 1 hne1
    have hz2 : z₀ ≠ z₀ + (α : ZMod (2 * α)) * s := by
      rcases hσz with rfl | rfl
      · simpa [s] using hne2
      · simpa [s, mul_neg, mul_one] using hneg (α : ZMod (2 * α)) hne2
    have hz3 : z₀ ≠ z₀ + (α : ZMod (2 * α)) * s + s := by
      rcases hσz with rfl | rfl
      · simpa [s] using hne3
      · have h3' : z₀ + (α : ZMod (2 * α)) * (-1) + (-1) = z₀ + -((α : ZMod (2 * α)) + 1) := by
          ring
        rw [show s = (-1 : ℤ) from rfl, Int.cast_neg, Int.cast_one, h3']
        exact hneg ((α : ZMod (2 * α)) + 1) (by simpa [add_assoc] using hne3)
    simp only [Pi.add_apply, f, Nat.cast_zero, zero_mul, mul_zero, add_zero, h2α]
    have hz₀ : d₀.1.2.2 = z₀ := rfl
    have hc : tetCoord σy σz d₀.1 = c := rfl
    simp [hz₀, hc, hz1, hz2, hz3]
  · intro d hne
    have h2α : (2 : ZMod (2 * α)) * (α : ZMod (2 * α)) = 0 := by
      have h := ZMod.natCast_self (2 * α); push_cast at h; exact h
    simp [Pi.add_apply, f, h2α, hne]

/-- **No-isolated-qubit lemma**: for $\alpha \ge 2$, any zero-syndrome operator $(a, b)$ having
at most one support qubit on a tetrahedral plane $u_{\sigma_y, \sigma_z}(d) = c$ must vanish
identically on that plane. -/
private lemma zero_on_tetPlane_of_card_le_one {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    {a b : ChamonData α α α → ZMod 2}
    (hsyn : chamonSyndrome a b = 0)
    (c : ZMod (2 * α))
    (hcard : (Finset.univ.filter fun d : ChamonData α α α =>
      tetCoord σy σz d.1 = c ∧ (a d ≠ 0 ∨ b d ≠ 0)).card ≤ 1) :
    ∀ d : ChamonData α α α, tetCoord σy σz d.1 = c → a d = 0 ∧ b d = 0 := by
  intro d₀ hd₀
  by_contra hne
  have hsupp : a d₀ ≠ 0 ∨ b d₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne h
  have hmem₀ : d₀ ∈ Finset.univ.filter (fun d : ChamonData α α α =>
      tetCoord σy σz d.1 = c ∧ (a d ≠ 0 ∨ b d ≠ 0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀, hsupp⟩
  have huniq : ∀ d : ChamonData α α α,
      tetCoord σy σz d.1 = c → d ≠ d₀ → a d = 0 ∧ b d = 0 := fun d hdc hdd₀ => by
    by_contra h
    have hs : a d ≠ 0 ∨ b d ≠ 0 := by by_contra h'; push Not at h'; exact h h'
    have hmem : d ∈ Finset.univ.filter (fun d : ChamonData α α α =>
        tetCoord σy σz d.1 = c ∧ (a d ≠ 0 ∨ b d ≠ 0)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdc, hs⟩
    exact hdd₀ (Finset.card_le_one.mp hcard d hmem d₀ hmem₀)
  have hsyn' : ∀ s, symplecticPairing (stabXVec s) (stabZVec s) a b = 0 := fun s => by
    simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn s
  obtain ⟨wx, hwx_mem, hwx1, hwx0⟩ := tetPlaneX_stab_of_ge_two hα σy σz hσy hσz d₀
  have hbx : b d₀ = 0 := by
    have h0 := symplecticPairing_stabSpace_of_comm hwx_mem a b hsyn'
    simp only [symplecticPairing_def, dotProduct, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at h0
    rw [Finset.sum_eq_single d₀] at h0
    · simpa [hwx1] using h0
    · intro d _ hne'
      by_cases hdc : tetCoord σy σz d.1 = c
      · rw [(huniq d hdc hne').2, mul_zero]
      · rw [hwx0 d (by rwa [hd₀]), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨wz, hwz_mem, hwz1, hwz0⟩ := tetPlaneZ_stab_of_ge_two hα σy σz hσy hσz d₀
  have hax : a d₀ = 0 := by
    have h0 := symplecticPairing_stabSpace_of_comm hwz_mem a b hsyn'
    simp only [symplecticPairing_def, dotProduct, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add] at h0
    rw [Finset.sum_eq_single d₀] at h0
    · simpa [hwz1] using h0
    · intro d _ hne'
      by_cases hdc : tetCoord σy σz d.1 = c
      · rw [(huniq d hdc hne').1, mul_zero]
      · rw [hwz0 d (by rwa [hd₀]), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact hne ⟨hax, hbx⟩

/-- **Pigeonhole + no-isolated-qubit**: if `pauliSymplecticWeight a b < 2 * α` (with `2 ≤ α`)
and `chamonSyndrome a b = 0`, then for any tetrahedral sign pair `(σy, σz)` there is an even
value `c : ZMod (2 * α)` on which `(a, b)` vanishes identically. -/
private lemma exists_empty_tetPlane_of_lt {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (σy σz : ℤ) (hσy : σy = 1 ∨ σy = -1) (hσz : σz = 1 ∨ σz = -1)
    {a b : ChamonData α α α → ZMod 2}
    (hsyn : chamonSyndrome a b = 0)
    (hwt : pauliSymplecticWeight a b < 2 * α) :
    ∃ c : ZMod (2 * α), coordParity c = 0 ∧
      ∀ d : ChamonData α α α, tetCoord σy σz d.1 = c → a d = 0 ∧ b d = 0 := by
  have : NeZero (2 * α) := ⟨by omega⟩
  let fiber : Fin α → Finset (ChamonData α α α) := fun k =>
    Finset.univ.filter fun d =>
      tetCoord σy σz d.1 = ((2 * k.val : ℕ) : ZMod (2 * α)) ∧ (a d ≠ 0 ∨ b d ≠ 0)
  have hsum_card : ∑ k : Fin α, (fiber k).card = pauliSymplecticWeight a b := by
    rw [pauliSymplecticWeight_def, ← Finset.card_biUnion]
    · congr 1; ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fiber]
      constructor
      · rintro ⟨_, _, hs⟩; exact hs
      · intro hs
        have hpar : coordParity (tetCoord σy σz d.1) = 0 := by
          rw [coordParity_tetCoord σy σz hσy hσz, d.2]
        have hcast : ((tetCoord σy σz d.1).val : ZMod 2) = 0 := by
          rw [coordParity_def, ZMod.castHom_apply, ZMod.cast_eq_val] at hpar; exact hpar
        obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
        have hlt : m < α := by have := ZMod.val_lt (tetCoord σy σz d.1); omega
        refine ⟨⟨m, hlt⟩, ?_, hs⟩
        rw [← hm, ZMod.natCast_zmod_val]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      have heq := (Finset.mem_filter.mp hd₁).2.1.symm.trans (Finset.mem_filter.mp hd₂).2.1
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      exact hne (Fin.ext (by omega))
  have hex : ∃ k : Fin α, (fiber k).card ≤ 1 := by
    by_contra hall; push Not at hall
    have hge : 2 * α ≤ ∑ k : Fin α, (fiber k).card := by
      calc 2 * α = ∑ _k : Fin α, 2 := by simp [mul_comm]
        _ ≤ ∑ k : Fin α, (fiber k).card := Finset.sum_le_sum fun k _ => hall k
    omega
  obtain ⟨k, hk⟩ := hex
  refine ⟨((2 * k.val : ℕ) : ZMod (2 * α)), by simp,
    zero_on_tetPlane_of_card_le_one hα σy σz hσy hσz hsyn _ hk⟩

/-! ### 3D tetrahedral peeling lemma (`Lemma 2`) -/

private lemma tetIndex_val_mul_two {α : ℕ} [NeZero α] (x : ZMod (2 * α))
    (hx : coordParity x = 0) : 2 * (x.val / 2) = x.val ∧ x.val / 2 < α := by
  have : NeZero (2 * α) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne α)⟩
  have hcast : (x.val : ZMod 2) = 0 := by
    rw [coordParity_def, ZMod.castHom_apply, ZMod.cast_eq_val] at hx; exact hx
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
  have hlt := ZMod.val_lt x
  omega

private lemma tetIndex_add_two {α : ℕ} [NeZero α] (x : ZMod (2 * α))
    (hx : coordParity x = 0) :
    (x + 2).val / 2 = if x.val / 2 + 1 < α then x.val / 2 + 1 else 0 := by
  have : NeZero (2 * α) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne α)⟩
  obtain ⟨heven, hlt⟩ := tetIndex_val_mul_two x hx
  have hval : (x + 2).val = (x.val + 2) % (2 * α) := by
    rw [ZMod.val_add, show (2 : ZMod (2 * α)) = ((2 : ℕ) : ZMod (2 * α)) by rfl,
      ZMod.val_natCast, Nat.add_mod_mod]
  rw [hval]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h2α : x.val + 2 = 2 * α := by omega
    rw [h2α, Nat.mod_self, Nat.zero_div]

private lemma tetIndex_sub_two {α : ℕ} [NeZero α] (x : ZMod (2 * α))
    (hx : coordParity x = 0) (hpos : 0 < x.val / 2) :
    (x - 2).val / 2 = x.val / 2 - 1 := by
  have : NeZero (2 * α) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne α)⟩
  obtain ⟨heven, hlt⟩ := tetIndex_val_mul_two x hx
  have hval : x - 2 = ((x.val - 2 : ℕ) : ZMod (2 * α)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; rfl
  rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega

private lemma rk_add_mul_sq_lt {k₁ k₂ k₃ α : ℕ} (h1 : k₁ < α) (h2 : k₂ < α) (h3 : k₃ < α) :
    k₁ * (α * α) + k₂ * α + k₃ < α * α * α := by
  have h23 : k₂ * α + k₃ + 1 ≤ α * α := by
    have hmul : (k₂ + 1) * α ≤ α * α := Nat.mul_le_mul_right α h2
    calc k₂ * α + k₃ + 1 ≤ k₂ * α + α := by omega
      _ = (k₂ + 1) * α := by ring
      _ ≤ α * α := hmul
  have hmul1 : (k₁ + 1) * (α * α) ≤ α * (α * α) := Nat.mul_le_mul_right (α * α) h1
  calc k₁ * (α * α) + k₂ * α + k₃ < k₁ * (α * α) + (k₂ * α + k₃ + 1) := by omega
    _ ≤ k₁ * (α * α) + α * α := Nat.add_le_add_left h23 _
    _ = (k₁ + 1) * (α * α) := by ring
    _ ≤ α * (α * α) := hmul1
    _ = α * α * α := by ring

/-- **3D tetrahedral peeling lemma**: for $\alpha \ge 2$, any zero-syndrome Pauli vector $(a, b)$
vanishing on one tetrahedral plane from each of the three families $(+,+,+)$, $(+,+,-)$, $(+,-,+)$
must belong to `chamonStabSpace α α α`. -/
private lemma mem_chamonStabSpace_of_three_empty_tetPlanes {α : ℕ} [NeZero α] (hα : 2 ≤ α)
    (c₁ c₂ c₃ : ZMod (2 * α))
    (hc₁ : coordParity c₁ = 0) (hc₂ : coordParity c₂ = 0) (hc₃ : coordParity c₃ = 0)
    {a b : ChamonData α α α → ZMod 2}
    (hsyn : chamonSyndrome a b = 0)
    (h1 : ∀ d : ChamonData α α α, tetCoord 1 1 d.1 = c₁ → a d = 0 ∧ b d = 0)
    (h2 : ∀ d : ChamonData α α α, tetCoord 1 (-1) d.1 = c₂ → a d = 0 ∧ b d = 0)
    (h3 : ∀ d : ChamonData α α α, tetCoord (-1) 1 d.1 = c₃ → a d = 0 ∧ b d = 0) :
    (a, b) ∈ chamonStabSpace α α α := by
  have hαpos : 0 < α := by omega
  let k₁ : ChamonData α α α → ℕ := fun d => (tetCoord 1 1 d.1 - c₁).val / 2
  let k₂ : ChamonData α α α → ℕ := fun d => (tetCoord 1 (-1) d.1 - c₂).val / 2
  let k₃ : ChamonData α α α → ℕ := fun d => (tetCoord (-1) 1 d.1 - c₃).val / 2
  let rk : ChamonData α α α → ℕ := fun d => k₁ d * (α * α) + k₂ d * α + k₃ d
  have hpar₁ : ∀ d : ChamonData α α α, coordParity (tetCoord 1 1 d.1 - c₁) = 0 := fun d => by
    rw [coordParity_sub, coordParity_tetCoord 1 1 (Or.inl rfl) (Or.inl rfl), d.2, hc₁, sub_self]
  have hpar₂ : ∀ d : ChamonData α α α, coordParity (tetCoord 1 (-1) d.1 - c₂) = 0 := fun d => by
    rw [coordParity_sub, coordParity_tetCoord 1 (-1) (Or.inl rfl) (Or.inr rfl), d.2, hc₂, sub_self]
  have hpar₃ : ∀ d : ChamonData α α α, coordParity (tetCoord (-1) 1 d.1 - c₃) = 0 := fun d => by
    rw [coordParity_sub, coordParity_tetCoord (-1) 1 (Or.inr rfl) (Or.inl rfl), d.2, hc₃, sub_self]
  have hk_lt : ∀ d : ChamonData α α α, k₁ d < α ∧ k₂ d < α ∧ k₃ d < α := fun d =>
    ⟨(tetIndex_val_mul_two _ (hpar₁ d)).2, (tetIndex_val_mul_two _ (hpar₂ d)).2,
     (tetIndex_val_mul_two _ (hpar₃ d)).2⟩
  have hk_zero_iff : ∀ d : ChamonData α α α,
      (k₁ d = 0 ↔ tetCoord 1 1 d.1 = c₁) ∧
      (k₂ d = 0 ↔ tetCoord 1 (-1) d.1 = c₂) ∧
      (k₃ d = 0 ↔ tetCoord (-1) 1 d.1 = c₃) := fun d => by
    have : NeZero (2 * α) := ⟨by omega⟩
    have haux : ∀ (x c : ZMod (2 * α)), coordParity (x - c) = 0 →
        ((x - c).val / 2 = 0 ↔ x = c) := fun x c hxc => by
      obtain ⟨heven, _⟩ := tetIndex_val_mul_two (x - c) hxc
      constructor
      · intro h0
        have hv0 : (x - c).val = 0 := by omega
        have hx0 : x - c = 0 := by rw [← ZMod.natCast_zmod_val (x - c), hv0, Nat.cast_zero]
        exact sub_eq_zero.mp hx0
      · intro hxc'; rw [hxc', sub_self, ZMod.val_zero, Nat.zero_div]
    exact ⟨haux _ _ (hpar₁ d), haux _ _ (hpar₂ d), haux _ _ (hpar₃ d)⟩
  have hrk_lt : ∀ d : ChamonData α α α, rk d < α * α * α := fun d =>
    rk_add_mul_sq_lt (hk_lt d).1 (hk_lt d).2.1 (hk_lt d).2.2
  have hshift : ∀ (d : ChamonData α α α) (v : ChamonSite α α α) (hv : siteParity v = 0),
      let d' : ChamonData α α α := ⟨d.1 + v, by rw [map_add, d.2, hv, add_zero]⟩
      (tetCoord 1 1 d'.1 - c₁ = (tetCoord 1 1 d.1 - c₁) + tetCoord 1 1 v) ∧
      (tetCoord 1 (-1) d'.1 - c₂ = (tetCoord 1 (-1) d.1 - c₂) + tetCoord 1 (-1) v) ∧
      (tetCoord (-1) 1 d'.1 - c₃ = (tetCoord (-1) 1 d.1 - c₃) + tetCoord (-1) 1 v) := by
    intro d v hv; refine ⟨?_, ?_, ?_⟩ <;> simp [tetCoord] <;> ring
  suffices hmain : ∀ N : ℕ, ∀ (a b : ChamonData α α α → ZMod 2),
      chamonSyndrome a b = 0 →
      (∀ d, k₁ d = 0 ∨ k₂ d = 0 ∨ k₃ d = 0 → a d = 0 ∧ b d = 0) →
      (∀ d, N ≤ rk d → a d = 0 ∧ b d = 0) →
      (a, b) ∈ chamonStabSpace α α α by
    exact hmain (α * α * α) a b hsyn
      (fun d hd => by
        rcases hd with h | h | h
        · exact h1 d ((hk_zero_iff d).1.mp h)
        · exact h2 d ((hk_zero_iff d).2.1.mp h)
        · exact h3 d ((hk_zero_iff d).2.2.mp h))
      (fun d hd => absurd hd (not_le.mpr (hrk_lt d)))
  intro N
  induction N with
  | zero =>
    intro a b _ _ hzero
    have ha0 : a = 0 := funext fun d => (hzero d (Nat.zero_le _)).1
    have hb0 : b = 0 := funext fun d => (hzero d (Nat.zero_le _)).2
    rw [ha0, hb0]; exact Submodule.zero_mem _
  | succ M ih =>
    intro a b hsyn' hbdry hhi
    have hvan : ∀ d : ChamonData α α α,
        (k₁ d = 0 ∨ k₂ d = 0 ∨ k₃ d = 0 ∨ M + 1 ≤ rk d) → a d = 0 ∧ b d = 0 := by
      intro d hd
      rcases hd with h | h | h | h
      · exact hbdry d (Or.inl h)
      · exact hbdry d (Or.inr (Or.inl h))
      · exact hbdry d (Or.inr (Or.inr h))
      · exact hhi d h
    have hinc : ∀ (x : ZMod (2 * α)), coordParity x = 0 →
        ((x + 2).val / 2 = 0 ∨ (x + 2).val / 2 = x.val / 2 + 1) := fun x hx => by
      rw [tetIndex_add_two x hx]; split_ifs <;> simp
    -- Step in k₁ increases rk by at least 1 regardless of k₂', k₃'
    have hrk_inc1 : ∀ d d' : ChamonData α α α, rk d = M → k₁ d' = k₁ d + 1 → M + 1 ≤ rk d' := by
      intro d d' hrk hk1'
      obtain ⟨_, hk2lt, hk3lt⟩ := hk_lt d
      have h23 : k₂ d * α + k₃ d + 1 ≤ α * α := by
        have hmul : (k₂ d + 1) * α ≤ α * α := Nat.mul_le_mul_right α hk2lt
        calc k₂ d * α + k₃ d + 1 ≤ k₂ d * α + α := by omega
          _ = (k₂ d + 1) * α := by ring
          _ ≤ α * α := hmul
      change M + 1 ≤ k₁ d' * (α * α) + k₂ d' * α + k₃ d'
      rw [← hrk, hk1']
      calc k₁ d * (α * α) + k₂ d * α + k₃ d + 1
          ≤ k₁ d * (α * α) + α * α := by omega
        _ = (k₁ d + 1) * (α * α) := by ring
        _ ≤ (k₁ d + 1) * (α * α) + k₂ d' * α + k₃ d' := by omega
    -- Step with k₁' = k₁ and k₂' = k₂ + 1 increases rk by at least 1 regardless of k₃'
    have hrk_inc2 : ∀ d d' : ChamonData α α α,
        rk d = M → k₁ d' = k₁ d → k₂ d' = k₂ d + 1 → M + 1 ≤ rk d' := by
      intro d d' hrk hk1' hk2'
      obtain ⟨_, _, hk3lt⟩ := hk_lt d
      change M + 1 ≤ k₁ d' * (α * α) + k₂ d' * α + k₃ d'
      rw [← hrk, hk1', hk2']
      calc k₁ d * (α * α) + k₂ d * α + k₃ d + 1
          ≤ k₁ d * (α * α) + k₂ d * α + α := by omega
        _ = k₁ d * (α * α) + (k₂ d + 1) * α := by ring
        _ ≤ k₁ d * (α * α) + (k₂ d + 1) * α + k₃ d' := by omega
    -- Helper: Probe A at s = d + exPlus gives b d = 0 for any d with rk d = M and k₁,k₂,k₃ ≥ 1.
    have hprobeA : ∀ d : ChamonData α α α, rk d = M →
        1 ≤ k₁ d → 1 ≤ k₂ d → 1 ≤ k₃ d → b d = 0 := by
      intro d hrk hk1 hk2 hk3
      let s : ChamonStabSite α α α :=
        ⟨d.1 + exPlus, parity_data_add_step d exPlus siteParity_exPlus⟩
      have h0 : symplecticPairing (stabXVec s) (stabZVec s) a b = 0 := by
        simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn' s
      rw [symplecticPairing_stab] at h0
      have hd_eq : (⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩ :
          ChamonData α α α) = d := Subtype.ext (by
        ext <;> simp [s, exPlus_def, exMinus_def])
      have hn1 : a ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ = 0 ∧
          b ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ = 0 := by
        let d' : ChamonData α α α := ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩
        have hstep := hshift d (exPlus + exPlus) (by rw [map_add, siteParity_exPlus]; decide)
        have heq : d' = ⟨d.1 + (exPlus + exPlus), by
            rw [map_add, d.2, map_add, siteParity_exPlus]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have ht1 : tetCoord 1 1 (exPlus + exPlus : ChamonSite α α α) = 2 := by
          simp [tetCoord, exPlus_def]; ring
        have h1' : k₁ d' = (tetCoord 1 1 d.1 - c₁ + 2).val / 2 := by
          simp only [k₁, heq, hstep.1, ht1]
        rcases hinc _ (hpar₁ d) with h0' | h1''
        · exact hvan d' (Or.inl (by rw [h1', h0']))
        · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc1 d d' hrk (by rw [h1', h1''])))))
      have hn2 : a ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ = 0 ∧
          b ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ = 0 := by
        let d' : ChamonData α α α := ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩
        have hstep := hshift d (exPlus + eyPlus)
          (by rw [map_add, siteParity_exPlus, siteParity_eyPlus]; decide)
        have heq : d' = ⟨d.1 + (exPlus + eyPlus), by
            rw [map_add, d.2, map_add, siteParity_exPlus, siteParity_eyPlus]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have ht1 : tetCoord 1 1 (exPlus + eyPlus : ChamonSite α α α) = 2 := by
          simp [tetCoord, exPlus_def, eyPlus_def]; ring
        have h1' : k₁ d' = (tetCoord 1 1 d.1 - c₁ + 2).val / 2 := by
          simp only [k₁, heq, hstep.1, ht1]
        rcases hinc _ (hpar₁ d) with h0' | h1''
        · exact hvan d' (Or.inl (by rw [h1', h0']))
        · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc1 d d' hrk (by rw [h1', h1''])))))
      have hn3 : a ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ = 0 ∧
          b ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ = 0 := by
        let d' : ChamonData α α α := ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩
        have hstep := hshift d (exPlus + ezPlus)
          (by rw [map_add, siteParity_exPlus, siteParity_ezPlus]; decide)
        have heq : d' = ⟨d.1 + (exPlus + ezPlus), by
            rw [map_add, d.2, map_add, siteParity_exPlus, siteParity_ezPlus]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have ht1 : tetCoord 1 1 (exPlus + ezPlus : ChamonSite α α α) = 2 := by
          simp [tetCoord, exPlus_def, ezPlus_def]; ring
        have h1' : k₁ d' = (tetCoord 1 1 d.1 - c₁ + 2).val / 2 := by
          simp only [k₁, heq, hstep.1, ht1]
        rcases hinc _ (hpar₁ d) with h0' | h1''
        · exact hvan d' (Or.inl (by rw [h1', h0']))
        · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc1 d d' hrk (by rw [h1', h1''])))))
      have hn4 : a ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ = 0 ∧
          b ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ = 0 := by
        let d' : ChamonData α α α := ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩
        have hstep := hshift d (exPlus + eyMinus)
          (by rw [map_add, siteParity_exPlus, siteParity_eyMinus]; decide)
        have heq : d' = ⟨d.1 + (exPlus + eyMinus), by
            rw [map_add, d.2, map_add, siteParity_exPlus, siteParity_eyMinus]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have ht1 : tetCoord 1 1 (exPlus + eyMinus : ChamonSite α α α) = 0 := by
          simp [tetCoord, exPlus_def, eyMinus_def]
        have ht2 : tetCoord 1 (-1) (exPlus + eyMinus : ChamonSite α α α) = 0 := by
          simp [tetCoord, exPlus_def, eyMinus_def]
        have ht3 : tetCoord (-1) 1 (exPlus + eyMinus : ChamonSite α α α) = 2 := by
          simp [tetCoord, exPlus_def, eyMinus_def]; ring
        have h1' : k₁ d' = k₁ d := by simp only [k₁, heq, hstep.1, ht1, add_zero]
        have h2' : k₂ d' = k₂ d := by simp only [k₂, heq, hstep.2.1, ht2, add_zero]
        have h3' : k₃ d' = (tetCoord (-1) 1 d.1 - c₃ + 2).val / 2 := by
          simp only [k₃, heq, hstep.2.2, ht3]
        rcases hinc _ (hpar₃ d) with h0' | h3''
        · exact hvan d' (Or.inr (Or.inr (Or.inl (by rw [h3', h0']))))
        · refine hvan d' (Or.inr (Or.inr (Or.inr ?_)))
          change M + 1 ≤ k₁ d' * (α * α) + k₂ d' * α + k₃ d'
          rw [← hrk, h1', h2', h3', h3'']
          change k₁ d * (α * α) + k₂ d * α + k₃ d + 1 ≤ k₁ d * (α * α) + k₂ d * α + (k₃ d + 1)
          omega
      have hn5 : a ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ = 0 ∧
          b ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ = 0 := by
        let d' : ChamonData α α α := ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩
        have hstep := hshift d (exPlus + ezMinus)
          (by rw [map_add, siteParity_exPlus, siteParity_ezMinus]; decide)
        have heq : d' = ⟨d.1 + (exPlus + ezMinus), by
            rw [map_add, d.2, map_add, siteParity_exPlus, siteParity_ezMinus]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have ht1 : tetCoord 1 1 (exPlus + ezMinus : ChamonSite α α α) = 0 := by
          simp [tetCoord, exPlus_def, ezMinus_def]
        have ht2 : tetCoord 1 (-1) (exPlus + ezMinus : ChamonSite α α α) = 2 := by
          simp [tetCoord, exPlus_def, ezMinus_def]; ring
        have ht3 : tetCoord (-1) 1 (exPlus + ezMinus : ChamonSite α α α) = 0 := by
          simp [tetCoord, exPlus_def, ezMinus_def]
        have h1' : k₁ d' = k₁ d := by simp only [k₁, heq, hstep.1, ht1, add_zero]
        have h2' : k₂ d' = (tetCoord 1 (-1) d.1 - c₂ + 2).val / 2 := by
          simp only [k₂, heq, hstep.2.1, ht2]
        rcases hinc _ (hpar₂ d) with h0' | h2''
        · exact hvan d' (Or.inr (Or.inl (by rw [h2', h0'])))
        · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc2 d d' hrk h1' (by rw [h2', h2''])))))
      rw [hd_eq, hn1.2, hn2.1, hn2.2, hn4.1, hn4.2, hn3.1, hn5.1] at h0
      simpa using h0
    -- Case split on the unique triple (m1, m2, m3) representing M in base α!
    let m1 := M / (α * α)
    let m2 := (M % (α * α)) / α
    let m3 := M % α
    have hdecomp : ∀ d : ChamonData α α α, rk d = M → k₁ d = m1 ∧ k₂ d = m2 ∧ k₃ d = m3 := by
      intro d hrk
      obtain ⟨_, h2lt, h3lt⟩ := hk_lt d
      have hM : M = k₁ d * (α * α) + k₂ d * α + k₃ d := hrk.symm
      have hrem : k₂ d * α + k₃ d < α * α := by
        have hmul : (k₂ d + 1) * α ≤ α * α := Nat.mul_le_mul_right α h2lt
        calc k₂ d * α + k₃ d < k₂ d * α + α := by omega
          _ = (k₂ d + 1) * α := by ring
          _ ≤ α * α := hmul
      have hm1 : m1 = k₁ d := by
        have h1 : M = (k₂ d * α + k₃ d) + (α * α) * k₁ d := by rw [hM]; ring
        rw [show m1 = M / (α * α) from rfl, h1, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hrem, zero_add]
      have hmod1 : M % (α * α) = k₂ d * α + k₃ d := by
        have h1 : M = (k₂ d * α + k₃ d) + (α * α) * k₁ d := by rw [hM]; ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
      have hm2 : m2 = k₂ d := by
        have h2 : M % (α * α) = k₃ d + α * k₂ d := by rw [hmod1]; ring
        rw [show m2 = (M % (α * α)) / α from rfl, h2, Nat.add_mul_div_left _ _ hαpos,
          Nat.div_eq_of_lt h3lt, zero_add]
      have hm3 : m3 = k₃ d := by
        have hM' : M = k₃ d + α * (k₁ d * α + k₂ d) := by rw [hM]; ring
        rw [show m3 = M % α from rfl, hM', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3lt]
      exact ⟨hm1.symm, hm2.symm, hm3.symm⟩
    have hclose : (∀ d : ChamonData α α α, rk d = M → a d = 0 ∧ b d = 0) →
        (a, b) ∈ chamonStabSpace α α α := fun hM0 =>
      ih a b hsyn' hbdry fun d hd => by
        rcases eq_or_lt_of_le hd with heq | hlt
        · exact hM0 d heq.symm
        · exact hhi d hlt
    by_cases hzero_coord : m1 = 0 ∨ m2 = 0 ∨ m3 = 0
    · exact hclose fun d hrk => by
        obtain ⟨hm1, hm2, hm3⟩ := hdecomp d hrk
        rw [← hm1, ← hm2, ← hm3] at hzero_coord
        exact hbdry d hzero_coord
    push Not at hzero_coord
    obtain ⟨hm1_ne, hm2_ne, hm3_ne⟩ := hzero_coord
    have hm1_pos : 1 ≤ m1 := Nat.pos_of_ne_zero hm1_ne
    have hm2_pos : 1 ≤ m2 := Nat.pos_of_ne_zero hm2_ne
    have hm3_pos : 1 ≤ m3 := Nat.pos_of_ne_zero hm3_ne
    by_cases hm1_eq1 : m1 = 1
    · -- Case 2: k₁ = 1. Probe D at s = d - ezPlus gives a d = 0!
      refine hclose fun d hrk => ?_
      obtain ⟨hd1, hd2, hd3⟩ := hdecomp d hrk
      have hbd : b d = 0 := hprobeA d hrk (by omega) (by omega) (by omega)
      let s : ChamonStabSite α α α :=
        ⟨d.1 + ezMinus, parity_data_add_step d ezMinus siteParity_ezMinus⟩
      have h0 : symplecticPairing (stabXVec s) (stabZVec s) a b = 0 := by
        simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn' s
      rw [symplecticPairing_stab] at h0
      have hd_eq : (⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ :
          ChamonData α α α) = d := Subtype.ext (by ext <;> simp [s, ezPlus_def, ezMinus_def])
      have hlow : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
          tetCoord 1 1 (ezMinus + e) = -2 →
          a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧ b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
        intro e he ht1
        let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
        have hstep := hshift d (ezMinus + e) (by rw [map_add, siteParity_ezMinus, he]; decide)
        have heq : d' = ⟨d.1 + (ezMinus + e), by
            rw [map_add, d.2, map_add, siteParity_ezMinus, he]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have hk1' : k₁ d' = 0 := by
          have hs2 : tetCoord 1 1 d'.1 - c₁ = (tetCoord 1 1 d.1 - c₁) - 2 := by
            rw [heq, hstep.1, ht1]; ring
          change (tetCoord 1 1 d'.1 - c₁).val / 2 = 0
          rw [hs2, tetIndex_sub_two _ (hpar₁ d) (by change 0 < k₁ d; omega)]
          change k₁ d - 1 = 0; omega
        exact hvan d' (Or.inl hk1')
      have hn_xm := hlow exMinus siteParity_exMinus
        (by simp [tetCoord, ezMinus_def, exMinus_def]; ring)
      have hn_ym := hlow eyMinus siteParity_eyMinus
        (by simp [tetCoord, ezMinus_def, eyMinus_def]; ring)
      have hn_zm := hlow ezMinus siteParity_ezMinus (by simp [tetCoord, ezMinus_def]; ring)
      have hup2 : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
          tetCoord 1 1 (ezMinus + e) = 0 → tetCoord 1 (-1) (ezMinus + e) = 2 →
          a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧ b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
        intro e he ht1 ht2
        let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
        have hstep := hshift d (ezMinus + e) (by rw [map_add, siteParity_ezMinus, he]; decide)
        have heq : d' = ⟨d.1 + (ezMinus + e), by
            rw [map_add, d.2, map_add, siteParity_ezMinus, he]; decide⟩ :=
          Subtype.ext (by simp [d', s]; abel)
        have h1' : k₁ d' = k₁ d := by simp only [k₁, heq, hstep.1, ht1, add_zero]
        have h2' : k₂ d' = (tetCoord 1 (-1) d.1 - c₂ + 2).val / 2 := by
          simp only [k₂, heq, hstep.2.1, ht2]
        rcases hinc _ (hpar₂ d) with h0' | h2''
        · exact hvan d' (Or.inr (Or.inl (by rw [h2', h0'])))
        · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc2 d d' hrk h1' (by rw [h2', h2''])))))
      have hn_xp := hup2 exPlus siteParity_exPlus
        (by simp [tetCoord, ezMinus_def, exPlus_def])
        (by simp [tetCoord, ezMinus_def, exPlus_def]; ring)
      have hn_yp := hup2 eyPlus siteParity_eyPlus
        (by simp [tetCoord, ezMinus_def, eyPlus_def])
        (by simp [tetCoord, ezMinus_def, eyPlus_def]; ring)
      rw [hd_eq, hn_xp.2, hn_xm.2, hn_yp.1, hn_yp.2, hn_ym.1, hn_ym.2, hn_zm.1] at h0
      exact ⟨by simpa using h0, hbd⟩
    · by_cases hm2_eq1 : m2 = 1
      · -- Case 3: k₁ ≥ 2, k₂ = 1. Probe C at s = d + ezPlus gives a d = 0!
        refine hclose fun d hrk => ?_
        obtain ⟨hd1, hd2, hd3⟩ := hdecomp d hrk
        have hbd : b d = 0 := hprobeA d hrk (by omega) (by omega) (by omega)
        let s : ChamonStabSite α α α :=
          ⟨d.1 + ezPlus, parity_data_add_step d ezPlus siteParity_ezPlus⟩
        have h0 : symplecticPairing (stabXVec s) (stabZVec s) a b = 0 := by
          simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn' s
        rw [symplecticPairing_stab] at h0
        have hd_eq : (⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ :
            ChamonData α α α) = d := Subtype.ext (by ext <;> simp [s, ezPlus_def, ezMinus_def])
        have hup1 : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
            tetCoord 1 1 (ezPlus + e) = 2 →
            a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧ b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
          intro e he ht1
          let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
          have hstep := hshift d (ezPlus + e) (by rw [map_add, siteParity_ezPlus, he]; decide)
          have heq : d' = ⟨d.1 + (ezPlus + e), by
              rw [map_add, d.2, map_add, siteParity_ezPlus, he]; decide⟩ :=
            Subtype.ext (by simp [d', s]; abel)
          have h1' : k₁ d' = (tetCoord 1 1 d.1 - c₁ + 2).val / 2 := by
            simp only [k₁, heq, hstep.1, ht1]
          rcases hinc _ (hpar₁ d) with h0' | h1''
          · exact hvan d' (Or.inl (by rw [h1', h0']))
          · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc1 d d' hrk (by rw [h1', h1''])))))
        have hlow2 : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
            tetCoord 1 (-1) (ezPlus + e) = -2 →
            a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧ b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
          intro e he ht2
          let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
          have hstep := hshift d (ezPlus + e) (by rw [map_add, siteParity_ezPlus, he]; decide)
          have heq : d' = ⟨d.1 + (ezPlus + e), by
              rw [map_add, d.2, map_add, siteParity_ezPlus, he]; decide⟩ :=
            Subtype.ext (by simp [d', s]; abel)
          have hk2' : k₂ d' = 0 := by
            have hs2 : tetCoord 1 (-1) d'.1 - c₂ = (tetCoord 1 (-1) d.1 - c₂) - 2 := by
              rw [heq, hstep.2.1, ht2]; ring
            change (tetCoord 1 (-1) d'.1 - c₂).val / 2 = 0
            rw [hs2, tetIndex_sub_two _ (hpar₂ d) (by change 0 < k₂ d; omega)]
            change k₂ d - 1 = 0; omega
          exact hvan d' (Or.inr (Or.inl hk2'))
        have hn_xp := hup1 exPlus siteParity_exPlus
          (by simp [tetCoord, ezPlus_def, exPlus_def]; ring)
        have hn_yp := hup1 eyPlus siteParity_eyPlus
          (by simp [tetCoord, ezPlus_def, eyPlus_def]; ring)
        have hn_zp := hup1 ezPlus siteParity_ezPlus (by simp [tetCoord, ezPlus_def]; ring)
        have hn_xm := hlow2 exMinus siteParity_exMinus
          (by simp [tetCoord, ezPlus_def, exMinus_def]; ring)
        have hn_ym := hlow2 eyMinus siteParity_eyMinus
          (by simp [tetCoord, ezPlus_def, eyMinus_def]; ring)
        rw [hd_eq, hn_xp.2, hn_xm.2, hn_yp.1, hn_yp.2, hn_ym.1, hn_ym.2, hn_zp.1] at h0
        exact ⟨by simpa using h0, hbd⟩
      · by_cases hm3_eq1 : m3 = 1
        · -- Case 4: k₁ ≥ 2, k₂ ≥ 2, k₃ = 1. Probe B at s = d + eyPlus gives a d + b d = 0!
          refine hclose fun d hrk => ?_
          obtain ⟨hd1, hd2, hd3⟩ := hdecomp d hrk
          have hbd : b d = 0 := hprobeA d hrk (by omega) (by omega) (by omega)
          let s : ChamonStabSite α α α :=
            ⟨d.1 + eyPlus, parity_data_add_step d eyPlus siteParity_eyPlus⟩
          have h0 : symplecticPairing (stabXVec s) (stabZVec s) a b = 0 := by
            simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn' s
          rw [symplecticPairing_stab] at h0
          have hd_eq : (⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ :
              ChamonData α α α) = d := Subtype.ext (by ext <;> simp [s, eyPlus_def, eyMinus_def])
          have hup1 : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
              tetCoord 1 1 (eyPlus + e) = 2 →
              a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧
              b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
            intro e he ht1
            let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
            have hstep := hshift d (eyPlus + e) (by rw [map_add, siteParity_eyPlus, he]; decide)
            have heq : d' = ⟨d.1 + (eyPlus + e), by
                rw [map_add, d.2, map_add, siteParity_eyPlus, he]; decide⟩ :=
              Subtype.ext (by simp [d', s]; abel)
            have h1' : k₁ d' = (tetCoord 1 1 d.1 - c₁ + 2).val / 2 := by
              simp only [k₁, heq, hstep.1, ht1]
            rcases hinc _ (hpar₁ d) with h0' | h1''
            · exact hvan d' (Or.inl (by rw [h1', h0']))
            · exact hvan d' (Or.inr (Or.inr (Or.inr (hrk_inc1 d d' hrk (by rw [h1', h1''])))))
          have hlow3 : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
              tetCoord (-1) 1 (eyPlus + e) = -2 →
              a ⟨s.1 + e, parity_add_step s e he⟩ = 0 ∧
              b ⟨s.1 + e, parity_add_step s e he⟩ = 0 := by
            intro e he ht3
            let d' : ChamonData α α α := ⟨s.1 + e, parity_add_step s e he⟩
            have hstep := hshift d (eyPlus + e) (by rw [map_add, siteParity_eyPlus, he]; decide)
            have heq : d' = ⟨d.1 + (eyPlus + e), by
                rw [map_add, d.2, map_add, siteParity_eyPlus, he]; decide⟩ :=
              Subtype.ext (by simp [d', s]; abel)
            have hk3' : k₃ d' = 0 := by
              have hs2 : tetCoord (-1) 1 d'.1 - c₃ = (tetCoord (-1) 1 d.1 - c₃) - 2 := by
                rw [heq, hstep.2.2, ht3]; ring
              change (tetCoord (-1) 1 d'.1 - c₃).val / 2 = 0
              rw [hs2, tetIndex_sub_two _ (hpar₃ d) (by change 0 < k₃ d; omega)]
              change k₃ d - 1 = 0; omega
            exact hvan d' (Or.inr (Or.inr (Or.inl hk3')))
          have hn_xp := hup1 exPlus siteParity_exPlus
            (by simp [tetCoord, eyPlus_def, exPlus_def]; ring)
          have hn_yp := hup1 eyPlus siteParity_eyPlus (by simp [tetCoord, eyPlus_def]; ring)
          have hn_zp := hup1 ezPlus siteParity_ezPlus
            (by simp [tetCoord, eyPlus_def, ezPlus_def]; ring)
          have hn_xm := hlow3 exMinus siteParity_exMinus
            (by simp [tetCoord, eyPlus_def, exMinus_def]; ring)
          have hn_zm := hlow3 ezMinus siteParity_ezMinus
            (by simp [tetCoord, eyPlus_def, ezMinus_def]; ring)
          rw [hd_eq, hn_xp.2, hn_xm.2, hn_yp.1, hn_yp.2, hn_zp.1, hn_zm.1, hbd] at h0
          exact ⟨by simpa using h0, hbd⟩
        · -- Case 5: k₁ ≥ 2, k₂ ≥ 2, k₃ ≥ 2. Peel off all d with rk d = M using S_{d - exPlus}!
          have hm1_ge2 : 2 ≤ m1 := by omega
          have hm2_ge2 : 2 ≤ m2 := by omega
          have hm3_ge2 : 2 ≤ m3 := by omega
          let R : Finset (ChamonData α α α) :=
            Finset.univ.filter fun d => rk d = M ∧ a d = 1
          let st : ChamonData α α α → ChamonStabSite α α α :=
            fun d => ⟨d.1 + exMinus, parity_data_add_step d exMinus siteParity_exMinus⟩
          let aS : ChamonData α α α → ZMod 2 := ∑ d ∈ R, stabXVec (st d)
          let bS : ChamonData α α α → ZMod 2 := ∑ d ∈ R, stabZVec (st d)
          have hS_mem : (aS, bS) ∈ chamonStabSpace α α α := by
            have h : (∑ d ∈ R, (stabXVec (st d), stabZVec (st d))) ∈ chamonStabSpace α α α :=
              Submodule.sum_mem _ fun d _ =>
                mem_chamonStabSpace_iff.mpr ⟨{st d}, by simp⟩
            have heq : (aS, bS) = ∑ d ∈ R, (stabXVec (st d), stabZVec (st d)) :=
              Prod.ext (by simp [aS, Prod.fst_sum]) (by simp [bS, Prod.snd_sum])
            rwa [heq]
          have hsynS : chamonSyndrome aS bS = 0 := by
            funext s
            have h0 := symplecticPairing_stabSpace_of_comm hS_mem (stabXVec s) (stabZVec s)
              (fun t => symplecticPairing_stab_stab t s)
            rwa [chamonSyndrome_def, symplecticPairing_comm]
          have hst_nbrs : ∀ d ∈ R, ∀ (d' : ChamonData α α α),
              (stabXVec (st d) d' ≠ 0 ∨ stabZVec (st d) d' ≠ 0) →
              (1 ≤ k₁ d' ∧ 1 ≤ k₂ d' ∧ 1 ≤ k₃ d') ∧ (d' = d ∨ rk d' < M) := by
            intro d hd d' hne
            obtain ⟨hrk_d, _⟩ := (Finset.mem_filter.mp hd).2
            obtain ⟨hd1, hd2, hd3⟩ := hdecomp d hrk_d
            have hd'mem : d'.1 = (st d).1 + exPlus ∨ d'.1 = (st d).1 + exMinus ∨
                d'.1 = (st d).1 + eyPlus ∨ d'.1 = (st d).1 + eyMinus ∨
                d'.1 = (st d).1 + ezPlus ∨ d'.1 = (st d).1 + ezMinus := by
              by_contra hno; push Not at hno
              obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hno
              rcases hne with hx | hz
              · exact hx (by simp [stabXVec_apply, siteInd_apply, h1', h2', h3', h4'])
              · exact hz (by simp [stabZVec_apply, siteInd_apply, h3', h4', h5', h6'])
            have hstep_check : ∀ (e : ChamonSite α α α) (he : siteParity e = 1),
                d'.1 = (st d).1 + e →
                ((tetCoord 1 1 (exMinus + e) = 0 ∨ tetCoord 1 1 (exMinus + e) = -2) ∧
                 (tetCoord 1 (-1) (exMinus + e) = 0 ∨ tetCoord 1 (-1) (exMinus + e) = -2) ∧
                 (tetCoord (-1) 1 (exMinus + e) = 0 ∨ tetCoord (-1) 1 (exMinus + e) = -2)) →
                (tetCoord 1 1 (exMinus + e) = -2 ∨ tetCoord 1 (-1) (exMinus + e) = -2 ∨
                  tetCoord (-1) 1 (exMinus + e) = -2) →
                (1 ≤ k₁ d' ∧ 1 ≤ k₂ d' ∧ 1 ≤ k₃ d') ∧ rk d' < M := by
              intro e he hd'e ⟨hc1', hc2', hc3'⟩ hstrict
              have hsh := hshift d (exMinus + e) (by rw [map_add, siteParity_exMinus, he]; decide)
              have heq : d' = ⟨d.1 + (exMinus + e), by
                  rw [map_add, d.2, map_add, siteParity_exMinus, he]; decide⟩ :=
                Subtype.ext (by rw [hd'e]; simp [st]; abel)
              have hk1_eq : (tetCoord 1 1 (exMinus + e) = 0 → k₁ d' = k₁ d) ∧
                  (tetCoord 1 1 (exMinus + e) = -2 → k₁ d' = k₁ d - 1) := by
                refine ⟨fun h0' => by simp only [k₁, heq, hsh.1, h0', add_zero],
                  fun hm2' => ?_⟩
                change (tetCoord 1 1 d'.1 - c₁).val / 2 = k₁ d - 1
                rw [heq, hsh.1, hm2', ← sub_eq_add_neg,
                  tetIndex_sub_two _ (hpar₁ d) (by change 0 < k₁ d; omega)]
              have hk2_eq : (tetCoord 1 (-1) (exMinus + e) = 0 → k₂ d' = k₂ d) ∧
                  (tetCoord 1 (-1) (exMinus + e) = -2 → k₂ d' = k₂ d - 1) := by
                refine ⟨fun h0' => by simp only [k₂, heq, hsh.2.1, h0', add_zero],
                  fun hm2' => ?_⟩
                change (tetCoord 1 (-1) d'.1 - c₂).val / 2 = k₂ d - 1
                rw [heq, hsh.2.1, hm2', ← sub_eq_add_neg,
                  tetIndex_sub_two _ (hpar₂ d) (by change 0 < k₂ d; omega)]
              have hk3_eq : (tetCoord (-1) 1 (exMinus + e) = 0 → k₃ d' = k₃ d) ∧
                  (tetCoord (-1) 1 (exMinus + e) = -2 → k₃ d' = k₃ d - 1) := by
                refine ⟨fun h0' => by simp only [k₃, heq, hsh.2.2, h0', add_zero],
                  fun hm2' => ?_⟩
                change (tetCoord (-1) 1 d'.1 - c₃).val / 2 = k₃ d - 1
                rw [heq, hsh.2.2, hm2', ← sub_eq_add_neg,
                  tetIndex_sub_two _ (hpar₃ d) (by change 0 < k₃ d; omega)]
              have h1b : 1 ≤ k₁ d' ∧ k₁ d' ≤ k₁ d := by
                rcases hc1' with h0' | hm2' <;> [rw [hk1_eq.1 h0']; rw [hk1_eq.2 hm2']] <;> omega
              have h2b : 1 ≤ k₂ d' ∧ k₂ d' ≤ k₂ d := by
                rcases hc2' with h0' | hm2' <;> [rw [hk2_eq.1 h0']; rw [hk2_eq.2 hm2']] <;> omega
              have h3b : 1 ≤ k₃ d' ∧ k₃ d' ≤ k₃ d := by
                rcases hc3' with h0' | hm2' <;> [rw [hk3_eq.1 h0']; rw [hk3_eq.2 hm2']] <;> omega
              refine ⟨⟨h1b.1, h2b.1, h3b.1⟩, ?_⟩
              change k₁ d' * (α * α) + k₂ d' * α + k₃ d' < M
              rw [← hrk_d]
              change k₁ d' * (α * α) + k₂ d' * α + k₃ d' < k₁ d * (α * α) + k₂ d * α + k₃ d
              have h2le : k₂ d' * α ≤ k₂ d * α := Nat.mul_le_mul_right α h2b.2
              rcases hstrict with hm2' | hm2' | hm2'
              · have h1lt : k₁ d' < k₁ d := by rw [hk1_eq.2 hm2']; omega
                have h1mul : k₁ d' * (α * α) + 1 ≤ k₁ d * (α * α) := by
                  have hle1 := Nat.mul_le_mul_right (α * α) h1lt
                  have hα2 : 1 ≤ α * α := Nat.mul_pos hαpos hαpos
                  calc k₁ d' * (α * α) + 1 ≤ k₁ d' * (α * α) + α * α := by omega
                    _ = (k₁ d' + 1) * (α * α) := by ring
                    _ ≤ k₁ d * (α * α) := hle1
                omega
              · have h1le : k₁ d' * (α * α) ≤ k₁ d * (α * α) :=
                  Nat.mul_le_mul_right (α * α) h1b.2
                have h2lt : k₂ d' < k₂ d := by rw [hk2_eq.2 hm2']; omega
                have h2mul : k₂ d' * α + 1 ≤ k₂ d * α := by
                  have hle2 := Nat.mul_le_mul_right α h2lt
                  calc k₂ d' * α + 1 ≤ k₂ d' * α + α := by omega
                    _ = (k₂ d' + 1) * α := by ring
                    _ ≤ k₂ d * α := hle2
                omega
              · have h1le : k₁ d' * (α * α) ≤ k₁ d * (α * α) :=
                  Nat.mul_le_mul_right (α * α) h1b.2
                have h3lt : k₃ d' < k₃ d := by rw [hk3_eq.2 hm2']; omega
                omega
            rcases hd'mem with h | h | h | h | h | h
            · have heq : d' = d :=
                Subtype.ext (by rw [h]; ext <;> simp [st, exPlus_def, exMinus_def])
              subst heq; exact ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩
            · have hr := hstep_check exMinus siteParity_exMinus h
                ⟨Or.inr (by simp [tetCoord, exMinus_def]; ring),
                 Or.inr (by simp [tetCoord, exMinus_def]; ring),
                 Or.inr (by simp [tetCoord, exMinus_def]; ring)⟩
                (Or.inl (by simp [tetCoord, exMinus_def]; ring))
              exact ⟨hr.1, Or.inr hr.2⟩
            · have hr := hstep_check eyPlus siteParity_eyPlus h
                ⟨Or.inl (by simp [tetCoord, exMinus_def, eyPlus_def]),
                 Or.inl (by simp [tetCoord, exMinus_def, eyPlus_def]),
                 Or.inr (by simp [tetCoord, exMinus_def, eyPlus_def]; ring)⟩
                (Or.inr (Or.inr (by simp [tetCoord, exMinus_def, eyPlus_def]; ring)))
              exact ⟨hr.1, Or.inr hr.2⟩
            · have hr := hstep_check eyMinus siteParity_eyMinus h
                ⟨Or.inr (by simp [tetCoord, exMinus_def, eyMinus_def]; ring),
                 Or.inr (by simp [tetCoord, exMinus_def, eyMinus_def]; ring),
                 Or.inl (by simp [tetCoord, exMinus_def, eyMinus_def])⟩
                (Or.inl (by simp [tetCoord, exMinus_def, eyMinus_def]; ring))
              exact ⟨hr.1, Or.inr hr.2⟩
            · have hr := hstep_check ezPlus siteParity_ezPlus h
                ⟨Or.inl (by simp [tetCoord, exMinus_def, ezPlus_def]),
                 Or.inr (by simp [tetCoord, exMinus_def, ezPlus_def]; ring),
                 Or.inl (by simp [tetCoord, exMinus_def, ezPlus_def])⟩
                (Or.inr (Or.inl (by simp [tetCoord, exMinus_def, ezPlus_def]; ring)))
              exact ⟨hr.1, Or.inr hr.2⟩
            · have hr := hstep_check ezMinus siteParity_ezMinus h
                ⟨Or.inr (by simp [tetCoord, exMinus_def, ezMinus_def]; ring),
                 Or.inl (by simp [tetCoord, exMinus_def, ezMinus_def]),
                 Or.inr (by simp [tetCoord, exMinus_def, ezMinus_def]; ring)⟩
                (Or.inl (by simp [tetCoord, exMinus_def, ezMinus_def]; ring))
              exact ⟨hr.1, Or.inr hr.2⟩
          have hst_self : ∀ d : ChamonData α α α,
              stabXVec (st d) d = 1 ∧ stabZVec (st d) d = 0 := fun d => by
            have h2ne : (2 : ZMod (2 * α)) ≠ 0 := zmod_two_ne_zero hα
            have h1ne : (1 : ZMod (2 * α)) ≠ 0 := fun h => h2ne (by linear_combination 2 * h)
            have hx1 : d.1 = (st d).1 + exPlus := by ext <;> simp [st, exPlus_def, exMinus_def]
            have hx2 : d.1 ≠ (st d).1 + exMinus := fun h => h2ne (by
              have hx := congrArg Prod.fst h; simp [st, exMinus_def] at hx; linear_combination hx)
            have hy1 : d.1 ≠ (st d).1 + eyPlus := fun h => h1ne (by
              have hx := congrArg Prod.fst h; simp [st, exMinus_def, eyPlus_def] at hx
              linear_combination hx)
            have hy2 : d.1 ≠ (st d).1 + eyMinus := fun h => h1ne (by
              have hx := congrArg Prod.fst h; simp [st, exMinus_def, eyMinus_def] at hx
              linear_combination hx)
            have hz1 : d.1 ≠ (st d).1 + ezPlus := fun h => h1ne (by
              have hx := congrArg Prod.fst h; simp [st, exMinus_def, ezPlus_def] at hx
              linear_combination hx)
            have hz2 : d.1 ≠ (st d).1 + ezMinus := fun h => h1ne (by
              have hx := congrArg Prod.fst h; simp [st, exMinus_def, ezMinus_def] at hx
              linear_combination hx)
            simp only [stabXVec_apply, stabZVec_apply, siteInd_apply]
            rw [ite_eq_left_iff.mpr (fun h => (h hx1).elim),
              ite_eq_right_iff.mpr (fun h => (hx2 h).elim),
              ite_eq_right_iff.mpr (fun h => (hy1 h).elim),
              ite_eq_right_iff.mpr (fun h => (hy2 h).elim),
              ite_eq_right_iff.mpr (fun h => (hz1 h).elim),
              ite_eq_right_iff.mpr (fun h => (hz2 h).elim)]
            simp only [add_zero, and_self]
          have hab' : (a + aS, b + bS) ∈ chamonStabSpace α α α := by
            refine ih (a + aS) (b + bS) ?_ ?_ ?_
            · rw [chamonSyndrome_add, hsyn', hsynS, add_zero]
            · intro d' hd'
              have hS0 : aS d' = 0 ∧ bS d' = 0 := by
                have hterm0 : ∀ d ∈ R, stabXVec (st d) d' = 0 ∧ stabZVec (st d) d' = 0 :=
                  fun d hd => by
                    by_contra h
                    have hne : stabXVec (st d) d' ≠ 0 ∨ stabZVec (st d) d' ≠ 0 := by
                      by_contra h'; push Not at h'; exact h h'
                    obtain ⟨⟨h1', h2', h3'⟩, _⟩ := hst_nbrs d hd d' hne
                    rcases hd' with h0 | h0 | h0 <;> omega
                exact ⟨by simp only [aS, Finset.sum_apply]; exact Finset.sum_eq_zero fun d hd =>
                    (hterm0 d hd).1,
                  by simp only [bS, Finset.sum_apply]; exact Finset.sum_eq_zero fun d hd =>
                    (hterm0 d hd).2⟩
              have hb0 := hbdry d' hd'
              exact ⟨by simp [hb0.1, hS0.1], by simp [hb0.2, hS0.2]⟩
            · intro d' hd'
              rcases eq_or_lt_of_le hd' with heq | hlt
              · have hrk' : rk d' = M := heq.symm
                obtain ⟨hd1, hd2, hd3⟩ := hdecomp d' hrk'
                have hbd' : b d' = 0 := hprobeA d' hrk' (by omega) (by omega) (by omega)
                have hother : ∀ d ∈ R, d ≠ d' →
                    stabXVec (st d) d' = 0 ∧ stabZVec (st d) d' = 0 := fun d hd hne => by
                  by_contra h
                  have hne' : stabXVec (st d) d' ≠ 0 ∨ stabZVec (st d) d' ≠ 0 := by
                    by_contra h'; push Not at h'; exact h h'
                  obtain ⟨_, hcases⟩ := hst_nbrs d hd d' hne'
                  rcases hcases with rfl | hlt'
                  · exact hne rfl
                  · omega
                have hbS0 : bS d' = 0 := by
                  simp only [bS, Finset.sum_apply]
                  refine Finset.sum_eq_zero fun d hd => ?_
                  by_cases hdd' : d = d'
                  · subst hdd'; exact (hst_self d).2
                  · exact (hother d hd hdd').2
                have haS_eq : aS d' = a d' := by
                  simp only [aS, Finset.sum_apply]
                  rcases zmod2_cases (a d') with ha0 | ha1
                  · rw [ha0]
                    refine Finset.sum_eq_zero fun d hd => ?_
                    have hdd' : d ≠ d' := fun heq' => by
                      have := (Finset.mem_filter.mp hd).2.2
                      rw [heq', ha0] at this; exact absurd this (by decide)
                    exact (hother d hd hdd').1
                  · have hd'R : d' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk', ha1⟩
                    rw [Finset.sum_eq_single d' (fun d hd hne => (hother d hd hne).1)
                      (fun h => (h hd'R).elim), (hst_self d').1, ha1]
                exact ⟨by simp [haS_eq, zmod2_add_self], by simp [hbd', hbS0]⟩
              · have hS0 : aS d' = 0 ∧ bS d' = 0 := by
                  have hterm0 : ∀ d ∈ R, stabXVec (st d) d' = 0 ∧ stabZVec (st d) d' = 0 :=
                    fun d hd => by
                      by_contra h
                      have hne : stabXVec (st d) d' ≠ 0 ∨ stabZVec (st d) d' ≠ 0 := by
                        by_contra h'; push Not at h'; exact h h'
                      obtain ⟨_, hcases⟩ := hst_nbrs d hd d' hne
                      rcases hcases with rfl | hlt'
                      · have := (Finset.mem_filter.mp hd).2.1; omega
                      · omega
                  exact ⟨by simp only [aS, Finset.sum_apply]; exact Finset.sum_eq_zero fun d hd =>
                      (hterm0 d hd).1,
                    by simp only [bS, Finset.sum_apply]; exact Finset.sum_eq_zero fun d hd =>
                      (hterm0 d hd).2⟩
                have hhi' := hhi d' hlt
                exact ⟨by simp [hhi'.1, hS0.1], by simp [hhi'.2, hS0.2]⟩
          have hsum := Submodule.add_mem (chamonStabSpace α α α) hab' hS_mem
          have heq_ab : (a + aS, b + bS) + (aS, bS) = (a, b) := by
            ext d <;> simp [add_assoc, zmod2_add_self]
          rwa [heq_ab] at hsum

/-! ### Section 1: Theorem 4 (`main.tex:528–535`) — Equal-dimension distance $d = 2\alpha$ -/

/-- **Theorem 4 (upper bound)** (`main.tex:528–535`): for equal dimensions
$\alpha_x = \alpha_y = \alpha_z = \alpha$, the rigid diagonal chain of Corollary 1 gives
$d \le 2\alpha$. -/
theorem theorem4_equal_dims_upper_bound (α : ℕ) [NeZero α] :
    QuantumCode.stabilizerMinDist (chamonStabilizer α α α) ≤ 2 * α := by
  obtain ⟨hnorm, hnot, hwt⟩ := corollary1_rigidChainX_equal α 1 (Or.inl rfl)
  exact (QuantumCode.stabilizerMinDist_le hnorm hnot).trans_eq hwt

/-- **Theorem 4 (lower bound)** (`main.tex:528–535`): for equal dimensions
$\alpha_x = \alpha_y = \alpha_z = \alpha$ with $\alpha \ge 2$, every nontrivial logical Pauli
operator has weight at least $2\alpha$. -/
theorem theorem4_equal_dims_lower_bound (α : ℕ) [NeZero α] (hα : 2 ≤ α) :
    2 * α ≤ QuantumCode.stabilizerMinDist (chamonStabilizer α α α) := by
  obtain ⟨hnorm₀, hnot₀, _⟩ := corollary1_rigidChainX_equal α 1 (Or.inl rfl)
  rw [QuantumCode.le_stabilizerMinDist_iff ⟨_, hnorm₀, hnot₀⟩]
  intro U hnorm hnot
  by_contra hlt
  push Not at hlt
  set a := (Matrix.pauliSymplecticRepr U).1
  set b := (Matrix.pauliSymplecticRepr U).2
  have hwt : pauliSymplecticWeight a b < 2 * α := by
    simpa [pauliWeight_def, a, b] using hlt
  have hsyn : chamonSyndrome a b = 0 := by
    funext s
    rw [chamonSyndrome_def]
    exact (mem_normalizer_chamon_iff U).mp hnorm s
  obtain ⟨c₁, hc₁, h1⟩ := exists_empty_tetPlane_of_lt hα 1 1 (Or.inl rfl) (Or.inl rfl) hsyn hwt
  obtain ⟨c₂, hc₂, h2⟩ := exists_empty_tetPlane_of_lt hα 1 (-1) (Or.inl rfl) (Or.inr rfl) hsyn hwt
  obtain ⟨c₃, hc₃, h3⟩ := exists_empty_tetPlane_of_lt hα (-1) 1 (Or.inr rfl) (Or.inl rfl) hsyn hwt
  have hstab := mem_chamonStabSpace_of_three_empty_tetPlanes hα c₁ c₂ c₃ hc₁ hc₂ hc₃ hsyn h1 h2 h3
  exact hnot ((mem_center_sup_chamon_iff U).mpr hstab)

/-- **Theorem 4 (exact equality)** (`main.tex:528–535`): for equal dimensions
$\alpha_x = \alpha_y = \alpha_z = \alpha \ge 2$, the Chamon model has exact code distance
$d = 2\alpha$. -/
theorem theorem4_equal_dims_distance (α : ℕ) [NeZero α] (hα : 2 ≤ α) :
    QuantumCode.stabilizerMinDist (chamonStabilizer α α α) = 2 * α :=
  le_antisymm (theorem4_equal_dims_upper_bound α) (theorem4_equal_dims_lower_bound α hα)

/-- **Boundary counterexample to Theorem 4 at $\alpha = 1$**: when
$\alpha_x = \alpha_y = \alpha_z = 1$, every six-body stabilizer collapses to the identity (since
$+1 = -1$ in $\mathbb{Z}_2$), so single-qubit Pauli operators are nontrivial logical operators
and the true code distance is $d = 1 \ne 2 \cdot 1$. -/
theorem theorem4_alpha_one_counterexample :
    QuantumCode.stabilizerMinDist (chamonStabilizer 1 1 1) = 1 ∧
    QuantumCode.stabilizerMinDist (chamonStabilizer 1 1 1) ≠ 2 * 1 := by
  have hstab0 : ∀ s : ChamonStabSite 1 1 1, stabXVec s = 0 ∧ stabZVec s = 0 := fun s => by
    have hx : (exPlus : ChamonSite 1 1 1) = exMinus := by
      rw [exPlus_def, exMinus_def]; ext <;> decide
    have hy : (eyPlus : ChamonSite 1 1 1) = eyMinus := by
      rw [eyPlus_def, eyMinus_def]; ext <;> decide
    have hz : (ezPlus : ChamonSite 1 1 1) = ezMinus := by
      rw [ezPlus_def, ezMinus_def]; ext <;> decide
    constructor <;> funext d <;>
      simp [stabXVec_apply, stabZVec_apply, hx, hy, hz, zmod2_add_self]
  let d₀ : ChamonData 1 1 1 := ⟨(0, 0, 0), by rw [siteParity_mk]; decide⟩
  let a₀ : ChamonData 1 1 1 → ZMod 2 := siteInd d₀.1
  let U₀ : Matrix.pauliGroup (ChamonData 1 1 1) := pauliXUnitary a₀
  have hnorm : U₀ ∈ Subgroup.normalizer
      ((chamonStabilizer 1 1 1).subgroupOf (Matrix.pauliGroup (ChamonData 1 1 1)) :
        Set (Matrix.pauliGroup (ChamonData 1 1 1))) := by
    rw [mem_normalizer_chamon_iff]
    intro s
    rw [(hstab0 s).1, (hstab0 s).2, symplecticPairing_zero_left]
  have hnot : U₀ ∉ Subgroup.center (Matrix.pauliGroup (ChamonData 1 1 1)) ⊔
      (chamonStabilizer 1 1 1).subgroupOf (Matrix.pauliGroup (ChamonData 1 1 1)) := by
    rw [mem_center_sup_chamon_iff, mem_chamonStabSpace_iff]
    rintro ⟨R, hR⟩
    have h0 : (∑ s ∈ R, stabXVec s) = 0 := Finset.sum_eq_zero fun s _ => (hstab0 s).1
    have ha0 := congrFun (congrArg Prod.fst hR) d₀
    simp only [U₀, pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary, h0, Pi.zero_apply,
      a₀, siteInd_apply, ↓reduceIte] at ha0
    exact absurd ha0 (by decide)
  have hwt : pauliWeight U₀ = 1 := by
    simp only [U₀, pauliXUnitary_def, pauliWeight_pauliHermUnitary, pauliSymplecticWeight_def,
      Pi.zero_apply]
    have hf : (Finset.univ.filter fun d : ChamonData 1 1 1 =>
        a₀ d ≠ 0 ∨ (0 : ZMod 2) ≠ 0) = {d₀} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false, or_false,
        Finset.mem_singleton, a₀, siteInd_apply]
      constructor
      · intro h; by_contra hne
        exact h (by simp [show d.1 ≠ d₀.1 from fun heq => hne (Subtype.ext heq)])
      · rintro rfl; simp
    rw [hf, Finset.card_singleton]
  have hle : QuantumCode.stabilizerMinDist (chamonStabilizer 1 1 1) ≤ 1 :=
    (QuantumCode.stabilizerMinDist_le hnorm hnot).trans_eq hwt
  have hpos : 0 < QuantumCode.stabilizerMinDist (chamonStabilizer 1 1 1) :=
    QuantumCode.stabilizerMinDist_pos_of_exists ⟨U₀, hnorm, hnot⟩
  have heq : QuantumCode.stabilizerMinDist (chamonStabilizer 1 1 1) = 1 := by omega
  exact ⟨heq, by omega⟩

/-! ### Section 2: General distance upper bound (`main.tex:574–577`) -/

/-- **General Chamon code distance upper bound** (`main.tex:574–577`): for any
$(\alpha_x, \alpha_y, \alpha_z)$ with $\beta_y = \alpha_y / \alpha$ odd, the rigid diagonal
$X$- and $Z$-chains of Corollary 1 give
$d \le \min(2\beta_y\beta_z\alpha, 2\beta_y\beta_x\alpha)$. -/
theorem general_distance_upper_bound {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hodd : Odd (αy / chamonGcd αx αy αz)) :
    let α := chamonGcd αx αy αz
    QuantumCode.stabilizerMinDist (chamonStabilizer αx αy αz) ≤
      min (2 * (αy / α) * (αz / α) * α) (2 * (αy / α) * (αx / α) * α) := by
  intro α
  obtain ⟨hnormX, hnotX, hwtX⟩ := corollary1_rigidChainX hodd 1 (Or.inl rfl)
  obtain ⟨hnormZ, hnotZ, hwtZ⟩ := corollary1_rigidChainZ hodd 1 (Or.inl rfl)
  exact le_min
    ((QuantumCode.stabilizerMinDist_le hnormX hnotX).trans_eq hwtX)
    ((QuantumCode.stabilizerMinDist_le hnormZ hnotZ).trans_eq hwtZ)

end

end Papers.arxiv_2303_05267
