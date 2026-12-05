module

/- Source paper attribution (adapted work):
   Adapted from: Projesh Nath Choudhury and Shivangi Yadav, "Sign regular matrices and variation
   diminution: Single-vector tests and characterizations, following Schoenberg, Gantmacher-Krein,
   and Motzkin", arXiv:2307.11822, https://arxiv.org/abs/2307.11822,
   https://doi.org/10.1090/proc/17026. Copyright (c) 2023-2024 Projesh Nath Choudhury and
   Shivangi Yadav, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SignRegularity.Order
public import PaperLib.Analysis.SignRegularity.SignVariations

/-!
# Variation-Diminishing Characterization of Strictly Sign-Regular Matrices

Block-sum column compression (`Matrix.signBlockMatrix`) along a vector's sign-block partition,
order-bounded variation diminution and endpoint-sign rigidity for strictly sign-regular matrices,
and the full characterization of real strictly sign-regular matrices of arbitrary dimensions via
the strong-to-weak variation-diminishing property `S⁺(A x) ≤ S⁻(x)`. While the source assumes
`m, n ≥ 1` throughout, `Matrix.isStrictlySignRegular_iff_strongSignChanges_mulVec_le` holds for
all `m n : ℕ` (both sides are vacuously satisfied when `m = 0` or `n = 0`).

## Main declarations

* Block-sum column compression: `Matrix.signBlockMatrix`, `Matrix.signBlockMatrix_def`,
  `Matrix.signBlockMatrix_apply`, `Matrix.mulVec_altUnitVec_signBlockMatrix`,
  `Matrix.det_submatrix_signBlockMatrix`,
  `Matrix.isStrictlySignRegularOfOrderWith_signBlockMatrix`,
  `Matrix.isStrictlySignRegularWith_signBlockMatrix`.
* Order-bounded variation diminution & endpoint signs:
  `Matrix.strongSignChanges_mulVec_le_of_isStrictlySignRegularOfOrderWith`,
  `Matrix.firstStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith`,
  `Matrix.lastStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith`.
* Variation-diminishing characterization of strict sign-regularity:
  `Matrix.det_submatrix_ne_zero_of_strongSignChanges_mulVec_le`,
  `Matrix.isStrictlySignRegular_of_strongSignChanges_mulVec_le`,
  `Matrix.strongSignChanges_mulVec_le_of_isStrictlySignRegular`,
  `Matrix.isStrictlySignRegular_iff_strongSignChanges_mulVec_le`.
* Concrete non-vacuity witnesses:
  `Matrix.exists_isStrictlySignRegularWith_alt_strongSignChanges_mulVec_le_finThree`,
  `Matrix.exists_isStrictlySignRegularWith_alt_strongSignChanges_mulVec_le_finTwoThree`.

## Source correspondence

* `SSR-VD-v7.tex` (`arXiv:2307.11822`):
  - `\label{A}` -> `Matrix.isStrictlySignRegular_iff_strongSignChanges_mulVec_le` (with forward
    direction `Matrix.det_submatrix_ne_zero_of_strongSignChanges_mulVec_le` and
    `Matrix.isStrictlySignRegular_of_strongSignChanges_mulVec_le`, and converse direction
    `Matrix.strongSignChanges_mulVec_le_of_isStrictlySignRegular`).
  - `\label{partition}` -> `Matrix.signBlockMatrix`,
    `Matrix.mulVec_altUnitVec_signBlockMatrix`, `Matrix.det_submatrix_signBlockMatrix`,
    `Matrix.isStrictlySignRegularOfOrderWith_signBlockMatrix`, and
    `Matrix.strongSignChanges_mulVec_le_of_isStrictlySignRegularOfOrderWith`.
  - `\label{thrmBeq1}` -> `firstStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith` and
    `Papers.arxiv_2307_11822.lastStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2307_11822

open Matrix

/-! ### 1. Private sign, partition, and combinatorics helpers -/

section PrivateHelpers

private lemma unitsInt_coe_ne_zero_real (u : ℤˣ) : ((u : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma unitsInt_eq_of_mul_pos {u v : ℤˣ} (h : 0 < ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ)) :
    u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> first | rfl | (norm_num at h)

private lemma sign_eq_of_mul_pos {u : ℤˣ} {a : ℝ} (h : 0 < ((u : ℤ) : ℝ) * a) :
    SignType.sign a = SignType.sign (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, sign_one] at h ⊢
    exact sign_pos h
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      Left.neg_pos_iff] at h ⊢
    exact sign_neg h

private lemma mul_pos_of_sign_eq {u : ℤˣ} {a : ℝ} (h : SignType.sign a = SignType.sign (u : ℤ)) :
    0 < ((u : ℤ) : ℝ) * a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, sign_one] at h ⊢
    exact sign_eq_one_iff.mp h
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      Left.neg_pos_iff] at h ⊢
    exact sign_eq_neg_one_iff.mp h

private lemma mul_abs_eq_of_mul_nonneg {σ : ℤˣ} {b : ℕ} {t : ℝ}
    (h : 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b * t) :
    (σ : ℝ) * (-1 : ℝ) ^ b * |t| = t := by
  have hσ_sq : (σ : ℝ) * (σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have hpow_sq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hc_sq : ((σ : ℝ) * (-1 : ℝ) ^ b) * ((σ : ℝ) * (-1 : ℝ) ^ b) = 1 := by
    calc ((σ : ℝ) * (-1 : ℝ) ^ b) * ((σ : ℝ) * (-1 : ℝ) ^ b)
        = ((σ : ℝ) * (σ : ℝ)) * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) := by ring
      _ = 1 := by rw [hσ_sq, hpow_sq, mul_one]
  have habs : |(σ : ℝ) * (-1 : ℝ) ^ b| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  have h1 : |t| = (σ : ℝ) * (-1 : ℝ) ^ b * t := by
    calc |t| = 1 * |t| := (one_mul _).symm
      _ = |(σ : ℝ) * (-1 : ℝ) ^ b| * |t| := by rw [habs]
      _ = |(σ : ℝ) * (-1 : ℝ) ^ b * t| := (abs_mul _ _).symm
      _ = (σ : ℝ) * (-1 : ℝ) ^ b * t := abs_of_nonneg h
  rw [h1, ← mul_assoc, hc_sq, one_mul]

private lemma exists_unique_block_of_partition {n r : ℕ} {s : Fin (r + 2) → ℕ}
    (hs_mono : StrictMono s) (hs0 : s 0 = 0) (hslast : s (Fin.last (r + 1)) = n) (k : Fin n) :
    ∃! b : Fin (r + 1), s b.castSucc ≤ k.1 ∧ k.1 < s b.succ := by
  let T : Finset (Fin (r + 1)) := Finset.univ.filter fun b : Fin (r + 1) ↦ s b.castSucc ≤ k.1
  have hT : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs0]⟩⟩
  let b₀ : Fin (r + 1) := T.max' hT
  have hb₀_le : s b₀.castSucc ≤ k.1 := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
  have hb₀_lt : k.1 < s b₀.succ := by
    by_cases hlast : b₀.1 = r
    · have hsucc : b₀.succ = Fin.last (r + 1) := Fin.ext (by simp [hlast])
      rw [hsucc, hslast]; exact k.2
    · let b' : Fin (r + 1) := ⟨b₀.1 + 1, by omega⟩
      by_contra hge; push Not at hge
      have hmem : b' ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [show b'.castSucc = b₀.succ from Fin.ext rfl]; exact hge⟩
      have hle := Finset.le_max' T b' hmem
      change b₀.1 + 1 ≤ b₀.1 at hle; omega
  refine ⟨b₀, ⟨hb₀_le, hb₀_lt⟩, fun b ⟨hb1, hb2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := hs_mono.monotone (show b.succ ≤ b₀.castSucc by change b.1 + 1 ≤ b₀.1; exact hlt)
    omega
  · have hle := hs_mono.monotone (show b₀.succ ≤ b.castSucc by change b₀.1 + 1 ≤ b.1; exact hgt)
    omega

private lemma strictMono_of_block_mem {n r p : ℕ} {s : Fin (r + 2) → ℕ}
    (hs_mono : StrictMono s) {cols : Fin p → Fin (r + 1)} (hcols : StrictMono cols)
    {k : Fin p → Fin n}
    (hk : ∀ a : Fin p, s (cols a).castSucc ≤ (k a).1 ∧ (k a).1 < s (cols a).succ) :
    StrictMono k := fun a b hab ↦ by
  have hcb : (cols a).succ ≤ (cols b).castSucc := by
    change (cols a).1 + 1 ≤ (cols b).1; exact hcols hab
  exact Nat.lt_of_lt_of_le (hk a).2 ((hs_mono.monotone hcb).trans (hk b).1)

private lemma mulVec_alt_comp_ne_zero {m r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin m) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularOfOrderWith (r + 1) ε)
    {rows : Fin (r + 1) → Fin m} (hrows : StrictMono rows) :
    (Y *ᵥ fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1) ∘ rows ≠ 0 := by
  intro h0
  have hmul : Y.submatrix rows id *ᵥ (fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1) = 0 := by
    ext a; simpa [mulVec, dotProduct] using congr_fun h0 a
  have hd_ne : (fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1) ≠ 0 := fun h ↦ by
    simpa using congr_fun h 0
  have hdet_zero : (Y.submatrix rows id).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hd_ne, hmul⟩
  have hdet_pos := hY (Nat.succ_pos r) le_rfl hrows strictMono_id
  rw [hdet_zero, mul_zero] at hdet_pos
  exact lt_irrefl 0 hdet_pos

private lemma const_of_succAbove_eq {m p : ℕ} {α : Type*}
    (f : {g : Fin p → Fin m // StrictMono g} → α)
    (hstep : ∀ (g : Fin (p + 1) → Fin m) (hg : StrictMono g) (l₁ l₂ : Fin (p + 1)),
      f ⟨g ∘ l₁.succAbove, hg.comp l₁.strictMono_succAbove⟩ =
        f ⟨g ∘ l₂.succAbove, hg.comp l₂.strictMono_succAbove⟩)
    (g₁ g₂ : {g : Fin p → Fin m // StrictMono g}) : f g₁ = f g₂ := by
  let S (g : {g : Fin p → Fin m // StrictMono g}) : Finset (Fin m) := Finset.univ.image g.1
  have hcard : ∀ g, (S g).card = p := fun g ↦ by
    rw [Finset.card_image_of_injective _ g.2.injective, Finset.card_univ, Fintype.card_fin]
  have heq_of_S : ∀ {u v : {g : Fin p → Fin m // StrictMono g}}, S u = S v → u = v := fun {u v} h ↦
    Subtype.ext <| u.2.eq_of_range_eq v.2 <| by
      ext x; simpa [S] using congrArg (x ∈ ·) h
  generalize hd : (S g₁ \ S g₂).card = d
  induction d generalizing g₁ with
  | zero =>
    have hsub : S g₁ ⊆ S g₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    rw [heq_of_S (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard]))]
  | succ d ih =>
    have hne1 : (S g₁ \ S g₂).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne1
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
    have hcard_sym : (S g₂ \ S g₁).card = (S g₁ \ S g₂).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm, hcard, hcard]
    have hne2 : (S g₂ \ S g₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne2
    obtain ⟨hb2, hb1⟩ := Finset.mem_sdiff.mp hb
    let T : Finset (Fin m) := insert b (S g₁)
    have hT_card : T.card = p + 1 := by rw [Finset.card_insert_of_notMem hb1, hcard]
    let e : Fin (p + 1) ↪o Fin m := T.orderEmbOfFin hT_card
    have hrange : ∀ x : Fin m, (∃ i : Fin (p + 1), e i = x) ↔ x ∈ T := fun x ↦ by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin T hT_card, Finset.mem_coe]
    obtain ⟨lb, hlb⟩ := (hrange b).mpr (Finset.mem_insert_self b (S g₁))
    obtain ⟨la, hla⟩ := (hrange a).mpr (Finset.mem_insert_of_mem ha1)
    have hS_succAbove : ∀ l : Fin (p + 1),
        S ⟨e ∘ l.succAbove, e.strictMono.comp l.strictMono_succAbove⟩ = T.erase (e l) := fun l ↦ by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
        Finset.mem_erase]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨fun h ↦ l.succAbove_ne u (e.injective h), (hrange _).mp ⟨_, rfl⟩⟩
      · rintro ⟨hne, hxT⟩
        obtain ⟨i, rfl⟩ := (hrange x).mpr hxT
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hne (congrArg e h))
        exact ⟨u, rfl⟩
    let g₃ : {g : Fin p → Fin m // StrictMono g} :=
      ⟨e ∘ la.succAbove, e.strictMono.comp la.strictMono_succAbove⟩
    have hg₁_eq : g₁ = ⟨e ∘ lb.succAbove, e.strictMono.comp lb.strictMono_succAbove⟩ :=
      heq_of_S <| by
        rw [hS_succAbove lb, hlb]
        exact (Finset.erase_insert hb1).symm
    have hSg₃ : S g₃ = T.erase a := by
      simpa [g₃, hla] using hS_succAbove la
    have hsdiff : S g₃ \ S g₂ = (S g₁ \ S g₂).erase a := by
      ext x
      rw [Finset.mem_sdiff, hSg₃, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxa, rfl | hx1⟩, hx2⟩
        · exact absurd hb2 hx2
        · exact ⟨hxa, hx1, hx2⟩
      · rintro ⟨hxa, hx1, hx2⟩
        exact ⟨⟨hxa, Or.inr hx1⟩, hx2⟩
    have hd' : (S g₃ \ S g₂).card = d := by
      rw [hsdiff, Finset.card_erase_of_mem ha, hd]; omega
    calc f g₁ = f ⟨e ∘ lb.succAbove, e.strictMono.comp lb.strictMono_succAbove⟩ := by rw [hg₁_eq]
      _ = f g₃ := hstep e e.strictMono lb la
      _ = f g₂ := ih g₃ hd'

private lemma weakSignChanges_eq_sum_adj_of_forall_ne_zero {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : ∀ i : Fin (p + 1), z i ≠ 0) :
    weakSignChanges z =
      ∑ r : Fin p, if SignType.sign (z r.castSucc) * SignType.sign (z r.succ) = -1 then 1 else 0 :=
  by
  induction p with
  | zero =>
    have hle := weakSignChanges_le_sub_one z
    simp only [Nat.sub_self, Nat.le_zero] at hle
    simpa using hle
  | succ p ih =>
    rw [weakSignChanges_def, List.ofFn_succ, List.signVariations_cons, Fin.sum_univ_succ]
    have hfirst : List.firstSign (List.ofFn fun i : Fin (p + 1) ↦ z i.succ) =
        SignType.sign (z (0 : Fin (p + 1)).succ) := by
      rw [List.ofFn_succ, List.firstSign_cons_of_ne_zero _ (hz (0 : Fin (p + 1)).succ)]
    rw [hfirst, ← weakSignChanges_def, ih (fun i ↦ hz i.succ)]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by rw [Fin.succ_castSucc])

end PrivateHelpers

/-! ### 2. Block-sum column compression and order-bounded variation diminution -/

section SignBlockMatrix

/-- The `m × (r + 1)` block-sum column compression of `A : Matrix (Fin m) (Fin n) ℝ` weighted by
`|x|` along a partition `s : Fin (r + 2) → ℕ`: column `b` sums `|x k| • A · k` over indices
`s b.castSucc ≤ k < s b.succ`. -/
def signBlockMatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (s : Fin (r + 2) → ℕ) : Matrix (Fin m) (Fin (r + 1)) ℝ :=
  Matrix.of fun i b ↦
    ∑ k : Fin n, if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| * A i k else 0

theorem signBlockMatrix_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (s : Fin (r + 2) → ℕ) :
    signBlockMatrix A x s = Matrix.of fun i b ↦
      ∑ k : Fin n, if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| * A i k else 0 :=
  rfl

@[simp, grind =] theorem signBlockMatrix_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (s : Fin (r + 2) → ℕ) (i : Fin m) (b : Fin (r + 1)) :
    signBlockMatrix A x s i b =
      ∑ k : Fin n, if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| * A i k else 0 :=
  rfl

/-- Along any valid sign-block partition `s` of `x` with initial sign `σ`, multiplying `A` by `x`
equals `σ` times the action of `signBlockMatrix A x s` on the alternating unit vector
`b ↦ (-1) ^ b`. -/
theorem mulVec_altUnitVec_signBlockMatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} {σ : ℤˣ} {s : Fin (r + 2) → ℕ}
    (hs_mono : StrictMono s) (hs0 : s 0 = 0) (hslast : s (Fin.last (r + 1)) = n)
    (hs_sign : ∀ b : Fin (r + 1), ∀ k : Fin n,
      s b.castSucc ≤ k.1 → k.1 < s b.succ → 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b.1 * x k) :
    A *ᵥ x = (σ : ℝ) • (signBlockMatrix A x s *ᵥ fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1) := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, signBlockMatrix_apply]
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨b₀, hb₀, hb₀_uniq⟩ := exists_unique_block_of_partition hs_mono hs0 hslast k
  symm
  rw [Finset.sum_eq_single b₀]
  · rw [ite_eq_left hb₀]
    have hmul := mul_abs_eq_of_mul_nonneg (hs_sign b₀ k hb₀.1 hb₀.2)
    calc (σ : ℝ) * (|x k| * A i k * (-1 : ℝ) ^ b₀.1)
        = ((σ : ℝ) * (-1 : ℝ) ^ b₀.1 * |x k|) * A i k := by ring
      _ = A i k * x k := by rw [hmul, mul_comm]
  · intro b _ hb
    exact ite_eq_right fun h ↦ hb (hb₀_uniq b h)
  · intro h; exact absurd (Finset.mem_univ b₀) h

/-- Multilinear expansion of every `p × p` minor of `signBlockMatrix A x s` as a `|x|`-weighted
sum over column tuples `k : Fin p → Fin n` selecting one index from each block `cols a`. -/
theorem det_submatrix_signBlockMatrix {m n r p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (s : Fin (r + 2) → ℕ) (rows : Fin p → Fin m) (cols : Fin p → Fin (r + 1)) :
    ((signBlockMatrix A x s).submatrix rows cols).det =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p → Fin n ↦
          ∀ a : Fin p, s (cols a).castSucc ≤ (k a).1 ∧ (k a).1 < s (cols a).succ),
        (∏ a : Fin p, |x (k a)|) * (A.submatrix rows k).det := by
  let S : Fin p → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun j : Fin n ↦ s (cols a).castSucc ≤ j.1 ∧ j.1 < s (cols a).succ
  have hpi : Fintype.piFinset S = Finset.univ.filter (fun k : Fin p → Fin n ↦
      ∀ a : Fin p, s (cols a).castSucc ≤ (k a).1 ∧ (k a).1 < s (cols a).succ) := by
    ext k; simp [S]
  rw [← hpi, det_apply]
  have hterm : ∀ τ : Equiv.Perm (Fin p),
      ∏ a : Fin p, ((signBlockMatrix A x s).submatrix rows cols) (τ a) a =
        ∑ k ∈ Fintype.piFinset S,
          (∏ a : Fin p, |x (k a)|) * ∏ a : Fin p, A (rows (τ a)) (k a) := fun τ ↦ by
    calc ∏ a : Fin p, ((signBlockMatrix A x s).submatrix rows cols) (τ a) a
        = ∏ a : Fin p, ∑ j ∈ S a, |x j| * A (rows (τ a)) j :=
          Finset.prod_congr rfl fun a _ ↦ by
            simp [submatrix_apply, signBlockMatrix_apply, S, Finset.sum_filter]
      _ = ∑ k ∈ Fintype.piFinset S, ∏ a : Fin p, |x (k a)| * A (rows (τ a)) (k a) :=
          Finset.prod_univ_sum S (fun a j ↦ |x j| * A (rows (τ a)) j)
      _ = ∑ k ∈ Fintype.piFinset S,
            (∏ a : Fin p, |x (k a)|) * ∏ a : Fin p, A (rows (τ a)) (k a) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.prod_mul_distrib
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [submatrix_apply, Units.smul_def, zsmul_eq_mul]
  ring

/-- Block-sum column compression preserves order-`q` strict sign-regularity with the same sign
pattern `ε` whenever `s` is strictly increasing and every block contains a nonzero entry of `x`. -/
theorem isStrictlySignRegularOfOrderWith_signBlockMatrix {m n r q : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {s : Fin (r + 2) → ℕ}
    (hA : A.IsStrictlySignRegularOfOrderWith q ε) (hs_mono : StrictMono s)
    (hs_nz : ∀ b : Fin (r + 1), ∃ k : Fin n, s b.castSucc ≤ k.1 ∧ k.1 < s b.succ ∧ x k ≠ 0) :
    (signBlockMatrix A x s).IsStrictlySignRegularOfOrderWith q ε := by
  intro p hp1 hpq rows cols hrows hcols
  rw [det_submatrix_signBlockMatrix, Finset.mul_sum]
  let F : Finset (Fin p → Fin n) := Finset.univ.filter fun k : Fin p → Fin n ↦
    ∀ a : Fin p, s (cols a).castSucc ≤ (k a).1 ∧ (k a).1 < s (cols a).succ
  have hnn : ∀ k ∈ F, 0 ≤ (ε p : ℝ) * ((∏ a : Fin p, |x (k a)|) * (A.submatrix rows k).det) := by
    intro k hk
    have hk_mem : ∀ a : Fin p, s (cols a).castSucc ≤ (k a).1 ∧ (k a).1 < s (cols a).succ :=
      (Finset.mem_filter.mp hk).2
    have hk_mono : StrictMono k := strictMono_of_block_mem hs_mono hcols hk_mem
    have hdet : 0 < (ε p : ℝ) * (A.submatrix rows k).det := hA hp1 hpq hrows hk_mono
    have hprod : 0 ≤ ∏ a : Fin p, |x (k a)| := Finset.prod_nonneg fun a _ ↦ abs_nonneg _
    have hmul : (ε p : ℝ) * ((∏ a : Fin p, |x (k a)|) * (A.submatrix rows k).det) =
        (∏ a : Fin p, |x (k a)|) * ((ε p : ℝ) * (A.submatrix rows k).det) := by ring
    rw [hmul]
    exact mul_nonneg hprod hdet.le
  choose f hf1 hf2 hfnz using hs_nz
  let k₀ : Fin p → Fin n := fun a ↦ f (cols a)
  have hk₀_mem : k₀ ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ ⟨hf1 (cols a), hf2 (cols a)⟩⟩
  have hk₀_mono : StrictMono k₀ :=
    strictMono_of_block_mem hs_mono hcols (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_pos :
      0 < (ε p : ℝ) * ((∏ a : Fin p, |x (k₀ a)|) * (A.submatrix rows k₀).det) := by
    have hdet : 0 < (ε p : ℝ) * (A.submatrix rows k₀).det := hA hp1 hpq hrows hk₀_mono
    have hprod : 0 < ∏ a : Fin p, |x (k₀ a)| :=
      Finset.prod_pos fun a _ ↦ abs_pos.mpr (hfnz (cols a))
    have hmul : (ε p : ℝ) * ((∏ a : Fin p, |x (k₀ a)|) * (A.submatrix rows k₀).det) =
        (∏ a : Fin p, |x (k₀ a)|) * ((ε p : ℝ) * (A.submatrix rows k₀).det) := by ring
    rw [hmul]
    exact mul_pos hprod hdet
  exact Finset.sum_pos' hnn ⟨k₀, hk₀_mem, hk₀_pos⟩

/-- Block-sum column compression preserves full strict sign-regularity with the same sign pattern
`ε` whenever `s` is strictly increasing and every block contains a nonzero entry of `x`. -/
theorem isStrictlySignRegularWith_signBlockMatrix {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {s : Fin (r + 2) → ℕ}
    (hA : A.IsStrictlySignRegularWith ε) (hs_mono : StrictMono s)
    (hs_nz : ∀ b : Fin (r + 1), ∃ k : Fin n, s b.castSucc ≤ k.1 ∧ k.1 < s b.succ ∧ x k ≠ 0) :
    (signBlockMatrix A x s).IsStrictlySignRegularWith ε :=
  fun p hp1 _ _ hr hc ↦
    isStrictlySignRegularOfOrderWith_signBlockMatrix (hA.ofOrder p) hs_mono hs_nz hp1 le_rfl hr hc

/-- Order-bounded variation diminution: if `A : Matrix (Fin m) (Fin n) ℝ` is strictly sign-regular
of order `S⁻(x) + 1` with pattern `ε` for a nonzero vector `x`, then `S⁺(A x) ≤ S⁻(x)`. -/
theorem strongSignChanges_mulVec_le_of_isStrictlySignRegularOfOrderWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (hA : A.IsStrictlySignRegularOfOrderWith (weakSignChanges x + 1) ε) :
    strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  set r := weakSignChanges x
  obtain ⟨σ, s, _, hs_mono, hs0, hslast, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  let Y : Matrix (Fin m) (Fin (r + 1)) ℝ := signBlockMatrix A x s
  let d : Fin (r + 1) → ℝ := fun b ↦ (-1 : ℝ) ^ b.1
  let w : Fin m → ℝ := Y *ᵥ d
  have hY : Y.IsStrictlySignRegularOfOrderWith (r + 1) ε :=
    isStrictlySignRegularOfOrderWith_signBlockMatrix hA hs_mono hs_nz
  have hAx : A *ᵥ x = (σ : ℝ) • w :=
    mulVec_altUnitVec_signBlockMatrix A hs_mono hs0 hslast hs_sign
  rw [hAx, strongSignChanges_smul_of_ne_zero (unitsInt_coe_ne_zero_real σ) w]
  by_cases hmr : m ≤ r
  · exact (strongSignChanges_le w).trans hmr
  · have hm1 : r + 1 ≤ m := by omega
    have hw_ne : w ≠ 0 := by
      intro h0
      exact mulVec_alt_comp_ne_zero hY (Fin.strictMono_castLE hm1)
        (funext fun a ↦ congr_fun h0 (Fin.castLE hm1 a))
    by_cases hmeq : m = r + 1
    · exact (strongSignChanges_le_sub_one_of_ne_zero hw_ne).trans (by omega)
    · by_contra hgt
      have hge : r + 1 ≤ strongSignChanges w := by omega
      obtain ⟨idx, θ, hidx, hsign⟩ :=
        (le_strongSignChanges_iff_exists_strictMono hw_ne (r + 1)).mp hge
      let M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
        Matrix.of fun i ↦ Fin.cons (w (idx i)) (Y (idx i))
      have hM_mul : M *ᵥ Fin.cons (-1 : ℝ) d = 0 := by
        ext i
        simp only [M, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hw_i : w (idx i) = ∑ b : Fin (r + 1), Y (idx i) b * d b := rfl
        linarith
      have hv_ne : (Fin.cons (-1 : ℝ) d : Fin (r + 2) → ℝ) ≠ 0 := fun h ↦ by
        have := congr_fun h 0
        simp at this
      have hM_det : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hM_mul⟩
      rw [Matrix.det_succ_column_zero M] at hM_det
      have hsub_eq : ∀ j : Fin (r + 2),
          M.submatrix j.succAbove Fin.succ = Y.submatrix (idx ∘ j.succAbove) id := fun j ↦ by
        ext a b; simp [M]
      have hsum_zero :
          ∑ j : Fin (r + 2),
            ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
              ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) = 0 := by
        have hmul := congrArg (((θ : ℝ) * (ε (r + 1) : ℝ)) * ·) hM_det
        rw [mul_zero, Finset.mul_sum] at hmul
        refine Eq.trans ?_ hmul
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsub_eq j]
        change ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
            ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) =
          (θ : ℝ) * (ε (r + 1) : ℝ) *
            ((-1 : ℝ) ^ j.1 * w (idx j) * (Y.submatrix (idx ∘ j.succAbove) id).det)
        ring
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (r + 2))),
          0 ≤ ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
            ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) := fun j _ ↦
        mul_nonneg (hsign j)
          (hY (Nat.succ_pos r) le_rfl (hidx.comp j.strictMono_succAbove) strictMono_id).le
      have hnz : ∃ j₀ : Fin (r + 2), w (idx j₀) ≠ 0 := by
        by_contra hall; push Not at hall
        exact mulVec_alt_comp_ne_zero hY (hidx.comp Fin.strictMono_castSucc)
          (funext fun a ↦ hall a.castSucc)
      obtain ⟨j₀, hj₀⟩ := hnz
      have hj₀_pos :
          0 < ((θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀)) *
            ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j₀.succAbove) id).det) := by
        have hne : (θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (unitsInt_coe_ne_zero_real θ)
            (pow_ne_zero _ (by norm_num))) hj₀
        exact mul_pos (lt_of_le_of_ne (hsign j₀) hne.symm)
          (hY (Nat.succ_pos r) le_rfl (hidx.comp j₀.strictMono_succAbove) strictMono_id)
      have hsum_pos :
          0 < ∑ j : Fin (r + 2),
            ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
              ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) :=
        Finset.sum_pos' hnn ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
      linarith

private lemma altSign_eq_of_isStrictlySignRegularOfOrderWith {m r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin m) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularOfOrderWith (r + 1) ε)
    {idx : Fin (r + 1) → Fin m} (hidx : StrictMono idx) {θ : ℤˣ}
    (hsign : ∀ j : Fin (r + 1),
      0 ≤ (θ : ℝ) * (-1 : ℝ) ^ j.1 * (Y *ᵥ fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1) (idx j)) :
    θ = (if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) := by
  let d : Fin (r + 1) → ℝ := fun b ↦ (-1 : ℝ) ^ b.1
  let w : Fin m → ℝ := Y *ᵥ d
  rcases r with _ | q
  · simp only [↓reduceIte, one_mul, Nat.zero_add]
    have hw0 : w (idx 0) = Y (idx 0) 0 := by simp [w, d, mulVec, dotProduct]
    have hY0 : 0 < (ε 1 : ℝ) * w (idx 0) := by
      rw [hw0]; exact hY.entry_sign le_rfl (idx 0) 0
    have hw0_ne : w (idx 0) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hY0; exact lt_irrefl 0 hY0
    have hθ0 : 0 < (θ : ℝ) * w (idx 0) := by
      have h0 := hsign 0
      simp only [Fin.val_zero, pow_zero, mul_one] at h0
      exact lt_of_le_of_ne h0 (mul_ne_zero (unitsInt_coe_ne_zero_real θ) hw0_ne).symm
    have hprod : 0 < ((θ : ℝ) * (ε 1 : ℝ)) * (w (idx 0) * w (idx 0)) := by
      have hmul := mul_pos hθ0 hY0
      have heq_mul : (θ : ℝ) * w (idx 0) * ((ε 1 : ℝ) * w (idx 0)) =
          ((θ : ℝ) * (ε 1 : ℝ)) * (w (idx 0) * w (idx 0)) := by ring
      rwa [heq_mul] at hmul
    exact unitsInt_eq_of_mul_pos (pos_of_mul_pos_left hprod (mul_self_nonneg _))
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    let B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ := Y.submatrix idx id
    have hBd : B *ᵥ d = w ∘ idx := by ext a; rfl
    have hdet_eq : B.det =
        ∑ j : Fin (q + 2), (-1 : ℝ) ^ j.1 *
          (Y.submatrix (idx ∘ j.succAbove) Fin.succ).det * w (idx j) := by
      have hadj := congr_fun (congrArg (· *ᵥ d) (Matrix.adjugate_mul B)) 0
      rw [← Matrix.mulVec_mulVec, hBd, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
      have hd0 : (B.det • d) 0 = B.det := by simp [d]
      rw [hd0] at hadj
      rw [← hadj]
      simp only [mulVec, dotProduct, Function.comp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      have hsub : B.submatrix j.succAbove (0 : Fin (q + 2)).succAbove =
          Y.submatrix (idx ∘ j.succAbove) Fin.succ := by
        ext a b; simp [B]
      rw [hsub]; simp
    have hsum_eq :
        (θ : ℝ) * (ε (q + 1) : ℝ) * B.det =
          ∑ j : Fin (q + 2),
            ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
              ((ε (q + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) Fin.succ).det) := by
      rw [hdet_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (q + 2))),
        0 ≤ ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
          ((ε (q + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) Fin.succ).det) := fun j _ ↦
      mul_nonneg (hsign j)
        (hY (Nat.succ_pos q) (Nat.le_succ (q + 1)) (hidx.comp j.strictMono_succAbove)
          Fin.strictMono_succ).le
    have hnz : ∃ j₀ : Fin (q + 2), w (idx j₀) ≠ 0 := by
      by_contra hall; push Not at hall
      exact mulVec_alt_comp_ne_zero hY hidx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hnz
    have hj₀_pos :
        0 < ((θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀)) *
          ((ε (q + 1) : ℝ) * (Y.submatrix (idx ∘ j₀.succAbove) Fin.succ).det) := by
      have hne : (θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (unitsInt_coe_ne_zero_real θ)
          (pow_ne_zero _ (by norm_num))) hj₀
      exact mul_pos (lt_of_le_of_ne (hsign j₀) hne.symm)
        (hY (Nat.succ_pos q) (Nat.le_succ (q + 1)) (hidx.comp j₀.strictMono_succAbove)
          Fin.strictMono_succ)
    have hlhs_pos : 0 < (θ : ℝ) * (ε (q + 1) : ℝ) * B.det :=
      hsum_eq.symm ▸ Finset.sum_pos' hnn ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
    have hB_pos : 0 < (ε (q + 2) : ℝ) * B.det :=
      hY (Nat.succ_pos (q + 1)) le_rfl hidx strictMono_id
    have hprod :
        0 < ((θ : ℝ) * (((ε (q + 1) * ε (q + 2) : ℤˣ) : ℤ) : ℝ)) * (B.det * B.det) := by
      have hmul := mul_pos hlhs_pos hB_pos
      have heq_mul : (θ : ℝ) * (ε (q + 1) : ℝ) * B.det * ((ε (q + 2) : ℝ) * B.det) =
          ((θ : ℝ) * (((ε (q + 1) * ε (q + 2) : ℤˣ) : ℤ) : ℝ)) * (B.det * B.det) := by
        simp only [Units.val_mul, Int.cast_mul]; ring
      rwa [heq_mul] at hmul
    exact unitsInt_eq_of_mul_pos (pos_of_mul_pos_left hprod (mul_self_nonneg _))

/-- First-endpoint strong sign rigidity under order-bounded strict sign-regularity: if `A` is
strictly sign-regular of order `r + 1` with pattern `ε` where `r = S⁻(x)`, `A x ≠ 0`, and
`S⁺(A x) = S⁻(x)`, then `firstStrongSign (A x)` equals `ε_r ε_{r+1}` (with `ε_0 = 1`) times
`firstNonzeroSign x`. -/
theorem firstStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (hA : A.IsStrictlySignRegularOfOrderWith (weakSignChanges x + 1) ε)
    (hAx : A *ᵥ x ≠ 0) (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    firstStrongSign (A *ᵥ x) =
      SignType.sign ((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤ) * firstNonzeroSign x := by
  set r := weakSignChanges x
  obtain ⟨σ, s, hσ, hs_mono, hs0, hslast, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  let Y : Matrix (Fin m) (Fin (r + 1)) ℝ := signBlockMatrix A x s
  let w : Fin m → ℝ := Y *ᵥ fun b : Fin (r + 1) ↦ (-1 : ℝ) ^ b.1
  have hY : Y.IsStrictlySignRegularOfOrderWith (r + 1) ε :=
    isStrictlySignRegularOfOrderWith_signBlockMatrix hA hs_mono hs_nz
  have hAx_eq : A *ᵥ x = (σ : ℝ) • w :=
    mulVec_altUnitVec_signBlockMatrix A hs_mono hs0 hslast hs_sign
  have hw_ne : w ≠ 0 := fun h0 ↦ hAx (by rw [hAx_eq, h0, smul_zero])
  have hw_var : strongSignChanges w = r := by
    rw [← strongSignChanges_smul_of_ne_zero (unitsInt_coe_ne_zero_real σ) w, ← hAx_eq]; exact heq
  obtain ⟨idx, θ, hidx, hsign⟩ :=
    (le_strongSignChanges_iff_exists_strictMono hw_ne r).mp hw_var.ge
  have hθ_first : SignType.sign (θ : ℤ) = firstStrongSign w :=
    sign_eq_firstStrongSign_of_strongSignChanges_eq hw_ne hw_var hidx hsign
  have hfirst_Ax : firstStrongSign (A *ᵥ x) = SignType.sign (θ : ℤ) * firstNonzeroSign x := by
    rw [hAx_eq, firstStrongSign_smul, sign_intCast, hσ, ← hθ_first, mul_comm]
  rw [hfirst_Ax, altSign_eq_of_isStrictlySignRegularOfOrderWith hY hidx hsign, Units.val_mul]

/-- Last-endpoint strong sign rigidity under order-bounded strict sign-regularity: if `A` is
strictly sign-regular of order `r + 1` with pattern `ε` where `r = S⁻(x)`, `A x ≠ 0`, and
`S⁺(A x) = S⁻(x)`, then `lastStrongSign (A x)` equals `ε_r ε_{r+1}` (with `ε_0 = 1`) times
`lastNonzeroSign x`. -/
theorem lastStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} (hx : x ≠ 0)
    (hA : A.IsStrictlySignRegularOfOrderWith (weakSignChanges x + 1) ε)
    (hAx : A *ᵥ x ≠ 0) (heq : strongSignChanges (A *ᵥ x) = weakSignChanges x) :
    lastStrongSign (A *ᵥ x) =
      SignType.sign ((if weakSignChanges x = 0 then (1 : ℤˣ) else ε (weakSignChanges x)) *
        ε (weakSignChanges x + 1) : ℤ) * lastNonzeroSign x := by
  rw [lastStrongSign_eq_pow_mul_firstStrongSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign, heq,
    firstStrongSign_mulVec_of_isStrictlySignRegularOfOrderWith hx hA hAx heq, mul_left_comm]

end SignBlockMatrix

/-! ### 3. Variation-diminishing characterization of strict sign-regularity -/

section TheoremA

/-- If `A : Matrix (Fin m) (Fin n) ℝ` satisfies `S⁺(A x) ≤ S⁻(x)` for all nonzero `x : Fin n → ℝ`,
then every `p × p` minor of `A` with strictly increasing row and column indices is nonzero. -/
theorem det_submatrix_ne_zero_of_strongSignChanges_mulVec_le {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hVD : ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x)
    {rows : Fin p → Fin m} {cols : Fin p → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (A.submatrix rows cols).det ≠ 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [det_isEmpty]
  · intro hdet
    obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : Fin n → ℝ := extendZero cols z
    have hx : x ≠ 0 := mt (extendZero_eq_zero_iff hcols.injective z).mp hz
    have hcomp : (A *ᵥ x) ∘ rows = 0 := by
      rw [mulVec_extendZero_comp A rows hcols.injective z, hMz]
    have hge : p ≤ strongSignChanges (A *ᵥ x) := by
      have hle := strongSignChanges_comp_strictMono_le (A *ᵥ x) hrows
      rwa [hcomp, strongSignChanges_zero] at hle
    have hle : strongSignChanges (A *ᵥ x) ≤ p - 1 :=
      (hVD x hx).trans
        ((weakSignChanges_extendZero hcols z).trans_le (weakSignChanges_le_sub_one z))
    omega

private lemma sign_det_submatrix_row_succAbove_eq {m n q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hVD : ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x)
    {rows' : Fin (q + 2) → Fin m} (hrows' : StrictMono rows')
    {cols : Fin (q + 1) → Fin n} (hcols : StrictMono cols) (l : Fin (q + 2)) :
    SignType.sign (A.submatrix (rows' ∘ (0 : Fin (q + 2)).succAbove) cols).det =
      SignType.sign (A.submatrix (rows' ∘ l.succAbove) cols).det := by
  refine Fin.cases rfl (fun l' ↦ ?_) l
  let B : Matrix (Fin (q + 2)) (Fin (q + 1)) ℝ := A.submatrix rows' cols
  let A₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := B.submatrix Fin.succ id
  let Aₗ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := B.submatrix l'.succ.succAbove id
  change SignType.sign A₀.det = SignType.sign Aₗ.det
  have hA₀_ne : A₀.det ≠ 0 := det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD
    (hrows'.comp Fin.strictMono_succ) hcols
  have hAₗ_ne : Aₗ.det ≠ 0 := det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD
    (hrows'.comp l'.succ.strictMono_succAbove) hcols
  let z : Fin (q + 1) → ℝ := fun b ↦ (-1 : ℝ) ^ b.1 * (Aₗ.submatrix Fin.succ b.succAbove).det
  have hBz : ∀ k : Fin (q + 2), (B *ᵥ z) k = (Aₗ.updateRow 0 (B k)).det := fun k ↦ by
    rw [Matrix.det_succ_row_zero (Aₗ.updateRow 0 (B k))]
    simp only [mulVec, dotProduct, z]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : (Aₗ.updateRow 0 (B k)).submatrix Fin.succ b.succAbove =
        Aₗ.submatrix Fin.succ b.succAbove := by
      ext u v; simp [Matrix.updateRow_apply, Fin.succ_ne_zero]
    rw [hsub, Matrix.updateRow_self]; ring
  have hBz0 : (B *ᵥ z) 0 = Aₗ.det := by
    rw [hBz 0]
    have hupd : Aₗ.updateRow 0 (B 0) = Aₗ := by
      ext a b
      refine Fin.cases ?_ (fun u ↦ by simp [Matrix.updateRow_apply, Fin.succ_ne_zero]) a
      simp [Aₗ, Matrix.updateRow_self]
    rw [hupd]
  have hBzl : (B *ᵥ z) l'.succ = (-1 : ℝ) ^ l'.1 * A₀.det := by
    have hA₀_exp := Matrix.det_succ_row A₀ l'
    have hsum_eq : A₀.det = (-1 : ℝ) ^ l'.1 * (B *ᵥ z) l'.succ := by
      rw [hA₀_exp]
      simp only [mulVec, dotProduct, z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub : A₀.submatrix l'.succAbove b.succAbove = Aₗ.submatrix Fin.succ b.succAbove := by
        ext u v; simp [A₀, Aₗ]
      rw [hsub, pow_add]
      change (-1 : ℝ) ^ l'.1 * (-1 : ℝ) ^ b.1 * B l'.succ b *
          (Aₗ.submatrix Fin.succ b.succAbove).det =
        (-1 : ℝ) ^ l'.1 * (B l'.succ b * ((-1 : ℝ) ^ b.1 * (Aₗ.submatrix Fin.succ b.succAbove).det))
      ring
    have hsq : (-1 : ℝ) ^ l'.1 * (-1 : ℝ) ^ l'.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsum_eq, ← mul_assoc, hsq, one_mul]
  have hBz_other : ∀ k : Fin (q + 2), k ≠ 0 → k ≠ l'.succ → (B *ᵥ z) k = 0 := fun k hk0 hkl ↦ by
    rw [hBz k]
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hkl
    have hv0 : v ≠ 0 := fun hv0 ↦ hk0 (by rw [← hv, hv0]; simp)
    obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hv0
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero u).symm ?_
    ext b
    simp [Matrix.updateRow_apply, Fin.succ_ne_zero, Aₗ, hv]
  let x : Fin n → ℝ := extendZero cols z
  have hz_ne : z ≠ 0 := fun h0 ↦ hAₗ_ne (by rw [← hBz0, h0, mulVec_zero, Pi.zero_apply])
  have hx_ne : x ≠ 0 := mt (extendZero_eq_zero_iff hcols.injective z).mp hz_ne
  have hcomp : (A *ᵥ x) ∘ rows' = B *ᵥ z := mulVec_extendZero_comp A rows' hcols.injective z
  have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 (rows' 0)
    rw [← Function.comp_apply (f := A *ᵥ x), hcomp, hBz0] at h
    exact hAₗ_ne h
  by_contra hne_sign
  let θ : ℤˣ := if 0 < Aₗ.det then 1 else -1
  have hθ_Aₗ : 0 < (θ : ℝ) * Aₗ.det := by
    by_cases hpos : 0 < Aₗ.det
    · simp [θ, hpos]
    · have hneg : Aₗ.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hAₗ_ne
      simp [θ, hpos, hneg]
  have hθ_A₀ : (θ : ℝ) * A₀.det < 0 := by
    have hs1 : SignType.sign Aₗ.det = SignType.sign (θ : ℤ) := sign_eq_of_mul_pos hθ_Aₗ
    have hnotpos : ¬ 0 < (θ : ℝ) * A₀.det := fun hpos ↦
      hne_sign ((sign_eq_of_mul_pos hpos).trans hs1.symm)
    exact lt_of_le_of_ne (not_lt.mp hnotpos)
      (mul_ne_zero (unitsInt_coe_ne_zero_real θ) hA₀_ne)
  have halt : ∀ k : Fin (q + 2), 0 ≤ (θ : ℝ) * (-1 : ℝ) ^ k.1 * (A *ᵥ x) (rows' k) := fun k ↦ by
    have hk_eq : (A *ᵥ x) (rows' k) = (B *ᵥ z) k := congr_fun hcomp k
    rw [hk_eq]
    by_cases hk0 : k = 0
    · subst hk0; rw [hBz0]; simpa using hθ_Aₗ.le
    · by_cases hkl : k = l'.succ
      · subst hkl; rw [hBzl]
        have hsq : (-1 : ℝ) ^ l'.1 * (-1 : ℝ) ^ l'.1 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hval : (θ : ℝ) * (-1 : ℝ) ^ l'.succ.1 * ((-1 : ℝ) ^ l'.1 * A₀.det) =
            -((θ : ℝ) * A₀.det) := by
          rw [Fin.val_succ, pow_succ]
          calc (θ : ℝ) * ((-1 : ℝ) ^ l'.1 * -1) * ((-1 : ℝ) ^ l'.1 * A₀.det)
              = -(((-1 : ℝ) ^ l'.1 * (-1 : ℝ) ^ l'.1) * ((θ : ℝ) * A₀.det)) := by ring
            _ = -((θ : ℝ) * A₀.det) := by rw [hsq, one_mul]
        rw [hval]; linarith
      · rw [hBz_other k hk0 hkl, mul_zero]
  have hge : q + 1 ≤ strongSignChanges (A *ᵥ x) :=
    (le_strongSignChanges_iff_exists_strictMono hAx_ne (q + 1)).mpr ⟨rows', θ, hrows', halt⟩
  have hle : strongSignChanges (A *ᵥ x) ≤ q := by
    have h1 := (hVD x hx_ne).trans
      ((weakSignChanges_extendZero hcols z).trans_le (weakSignChanges_le_sub_one z))
    simpa using h1
  omega

private lemma sign_det_submatrix_col_succAbove_adj {m n q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hVD : ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x)
    {rows₀ : Fin (q + 1) → Fin m} (hrows₀ : StrictMono rows₀)
    {cols' : Fin (q + 2) → Fin n} (hcols' : StrictMono cols') (r : Fin (q + 1)) :
    SignType.sign (A.submatrix rows₀ (cols' ∘ r.castSucc.succAbove)).det =
      SignType.sign (A.submatrix rows₀ (cols' ∘ r.succ.succAbove)).det := by
  let d : Fin (q + 2) → ℝ := fun t ↦ (A.submatrix rows₀ (cols' ∘ t.succAbove)).det
  let z : Fin (q + 2) → ℝ := fun t ↦ (-1 : ℝ) ^ t.1 * d t
  have hd_ne : ∀ t : Fin (q + 2), d t ≠ 0 := fun t ↦
    det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD hrows₀
      (hcols'.comp t.strictMono_succAbove)
  have hz_ne : ∀ t : Fin (q + 2), z t ≠ 0 := fun t ↦
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (hd_ne t)
  let x : Fin n → ℝ := extendZero cols' z
  have hx_ne : x ≠ 0 :=
    mt (extendZero_eq_zero_iff hcols'.injective z).mp fun h0 ↦ hz_ne 0 (congr_fun h0 0)
  have hcomp : (A *ᵥ x) ∘ rows₀ = 0 := by
    rw [mulVec_extendZero_comp A rows₀ hcols'.injective z]
    ext i
    let M : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
      Matrix.of fun a t ↦ A (Fin.cases (rows₀ i) rows₀ a) (cols' t)
    have hM_zero : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm <| by
      ext t; simp [M]
    rw [Matrix.det_succ_row_zero M] at hM_zero
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
    rw [← hM_zero]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub : M.submatrix Fin.succ t.succAbove = A.submatrix rows₀ (cols' ∘ t.succAbove) := by
      ext u v; simp [M]
    rw [hsub]
    change A (rows₀ i) (cols' t) * ((-1 : ℝ) ^ t.1 * d t) =
      (-1 : ℝ) ^ t.1 * A (rows₀ i) (cols' t) * d t
    ring
  have hge : q + 1 ≤ weakSignChanges z := by
    have h1 := strongSignChanges_comp_strictMono_le (A *ᵥ x) hrows₀
    rw [hcomp, strongSignChanges_zero] at h1
    exact (h1.trans (hVD x hx_ne)).trans_eq (weakSignChanges_extendZero hcols' z)
  rw [weakSignChanges_eq_sum_adj_of_forall_ne_zero hz_ne] at hge
  have hprod_neg : SignType.sign (z r.castSucc) * SignType.sign (z r.succ) = -1 := by
    by_contra hne
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin (q + 1)))
      (fun j ↦ if SignType.sign (z j.castSucc) * SignType.sign (z j.succ) = -1 then 1 else 0)
      (Finset.mem_univ r)).symm
    rw [hsplit, ite_eq_right hne, Nat.zero_add] at hge
    have hle_rest :
        ∑ j ∈ (Finset.univ : Finset (Fin (q + 1))).erase r,
          (if SignType.sign (z j.castSucc) * SignType.sign (z j.succ) = -1 then 1 else 0) ≤ q := by
      have h1 := Finset.sum_le_card_nsmul ((Finset.univ : Finset (Fin (q + 1))).erase r)
        (fun j ↦ if SignType.sign (z j.castSucc) * SignType.sign (z j.succ) = -1 then 1 else 0) 1
        (fun j _ ↦ by split_ifs <;> omega)
      rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin] at h1
      simpa using h1
    omega
  have hsign_mul : SignType.sign (d r.castSucc) * SignType.sign (d r.succ) = 1 := by
    have h1 : SignType.sign (z r.castSucc) * SignType.sign (z r.succ) =
        -(SignType.sign (d r.castSucc) * SignType.sign (d r.succ)) := by
      simp only [z, sign_mul, sign_pow, Left.sign_neg, sign_one, Fin.val_castSucc, Fin.val_succ,
        pow_succ]
      have hsq : (-1 : SignType) ^ r.1 * (-1 : SignType) ^ r.1 = 1 := by
        rw [← mul_pow]; exact one_pow r.1
      calc (-1 : SignType) ^ r.1 * SignType.sign (d r.castSucc) *
              ((-1 : SignType) ^ r.1 * (-1 : SignType) * SignType.sign (d r.succ))
          = ((-1 : SignType) ^ r.1 * (-1 : SignType) ^ r.1) *
              ((-1 : SignType) * (SignType.sign (d r.castSucc) * SignType.sign (d r.succ))) := by
            ac_rfl
        _ = -(SignType.sign (d r.castSucc) * SignType.sign (d r.succ)) := by
            rw [hsq, one_mul, neg_one_mul]
    rw [h1] at hprod_neg
    exact neg_injective (by simpa using hprod_neg)
  have hne1 : SignType.sign (d r.castSucc) ≠ 0 := sign_ne_zero.mpr (hd_ne r.castSucc)
  have hne2 : SignType.sign (d r.succ) ≠ 0 := sign_ne_zero.mpr (hd_ne r.succ)
  revert hne1 hne2 hsign_mul
  cases SignType.sign (d r.castSucc) <;> cases SignType.sign (d r.succ) <;> decide

private lemma sign_det_submatrix_const {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hVD : ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x)
    (hp : 1 ≤ p) {rows₁ rows₂ : Fin p → Fin m} {cols₁ cols₂ : Fin p → Fin n}
    (hr₁ : StrictMono rows₁) (hc₁ : StrictMono cols₁)
    (hr₂ : StrictMono rows₂) (hc₂ : StrictMono cols₂) :
    SignType.sign (A.submatrix rows₁ cols₁).det =
      SignType.sign (A.submatrix rows₂ cols₂).det := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hrow : ∀ (cols : Fin (q + 1) → Fin n) (hcols : StrictMono cols)
      (r₁ r₂ : Fin (q + 1) → Fin m) (hr₁' : StrictMono r₁) (hr₂' : StrictMono r₂),
      SignType.sign (A.submatrix r₁ cols).det = SignType.sign (A.submatrix r₂ cols).det := by
    intro cols hcols r₁ r₂ hr₁' hr₂'
    exact const_of_succAbove_eq
      (fun g : {g : Fin (q + 1) → Fin m // StrictMono g} ↦
        SignType.sign (A.submatrix g.1 cols).det)
      (fun g hg l₁ l₂ ↦
        (sign_det_submatrix_row_succAbove_eq hVD hg hcols l₁).symm.trans
          (sign_det_submatrix_row_succAbove_eq hVD hg hcols l₂))
      ⟨r₁, hr₁'⟩ ⟨r₂, hr₂'⟩
  have hcol :
      SignType.sign (A.submatrix rows₂ cols₁).det =
        SignType.sign (A.submatrix rows₂ cols₂).det := by
    refine const_of_succAbove_eq
      (fun g : {g : Fin (q + 1) → Fin n // StrictMono g} ↦
        SignType.sign (A.submatrix rows₂ g.1).det)
      (fun g hg l₁ l₂ ↦ ?_) ⟨cols₁, hc₁⟩ ⟨cols₂, hc₂⟩
    have hall : ∀ l : Fin (q + 2),
        SignType.sign (A.submatrix rows₂ (g ∘ (0 : Fin (q + 2)).succAbove)).det =
          SignType.sign (A.submatrix rows₂ (g ∘ l.succAbove)).det := fun l ↦ by
      induction l using Fin.induction with
      | zero => rfl
      | succ r ih => exact ih.trans (sign_det_submatrix_col_succAbove_adj hVD hr₂ hg r)
    exact (hall l₁).symm.trans (hall l₂)
  exact (hrow cols₁ hc₁ rows₁ rows₂ hr₁ hr₂).trans hcol

/-- Forward direction of the variation-diminishing characterization: if `A` is an `m × n` real
matrix satisfying `S⁺(A x) ≤ S⁻(x)` for all nonzero `x : Fin n → ℝ`, then `A` is strictly
sign-regular. -/
theorem isStrictlySignRegular_of_strongSignChanges_mulVec_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hVD : ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x) :
    A.IsStrictlySignRegular := by
  let ε : ℕ → ℤˣ := fun p ↦
    if hp : 1 ≤ p ∧ p ≤ min m n then
      if 0 < (A.submatrix (Fin.castLE (hp.2.trans (min_le_left m n)))
          (Fin.castLE (hp.2.trans (min_le_right m n)))).det then 1 else -1
    else 1
  refine ⟨ε, fun p hp rows cols hrows hcols ↦ ?_⟩
  have hpm : p ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  have hpn : p ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  have hp_min : 1 ≤ p ∧ p ≤ min m n := ⟨hp, le_min hpm hpn⟩
  let rows₀ : Fin p → Fin m := Fin.castLE hpm
  let cols₀ : Fin p → Fin n := Fin.castLE hpn
  have hdet₀_ne : (A.submatrix rows₀ cols₀).det ≠ 0 :=
    det_submatrix_ne_zero_of_strongSignChanges_mulVec_le hVD
      (Fin.strictMono_castLE hpm) (Fin.strictMono_castLE hpn)
  have hε_pos : 0 < (ε p : ℝ) * (A.submatrix rows₀ cols₀).det := by
    simp only [ε, dite_eq_left hp_min]
    by_cases hpos : 0 < (A.submatrix rows₀ cols₀).det
    · simp [rows₀, cols₀, hpos]
    · have hneg : (A.submatrix rows₀ cols₀).det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet₀_ne
      simp [rows₀, cols₀, hpos, hneg]
  have hsign : SignType.sign (A.submatrix rows cols).det = SignType.sign (ε p : ℤ) :=
    (sign_det_submatrix_const hVD hp hrows hcols
      (Fin.strictMono_castLE hpm) (Fin.strictMono_castLE hpn)).trans
      (sign_eq_of_mul_pos hε_pos)
  exact mul_pos_of_sign_eq hsign

/-- Converse direction of the variation-diminishing characterization: every real strictly
sign-regular matrix `A : Matrix (Fin m) (Fin n) ℝ` satisfies `S⁺(A x) ≤ S⁻(x)` for all nonzero
`x : Fin n → ℝ`. -/
theorem strongSignChanges_mulVec_le_of_isStrictlySignRegular {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegular) :
    ∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  obtain ⟨ε, hε⟩ := hA
  exact fun x hx ↦ strongSignChanges_mulVec_le_of_isStrictlySignRegularOfOrderWith hx (hε.ofOrder _)

/-- **Variation-diminishing characterization of strictly sign-regular matrices**: a real `m × n`
matrix `A` satisfies `S⁺(A x) ≤ S⁻(x)` for all nonzero `x ∈ ℝⁿ` if and only if `A` is strictly
sign-regular. -/
theorem isStrictlySignRegular_iff_strongSignChanges_mulVec_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x) ↔
      A.IsStrictlySignRegular :=
  ⟨isStrictlySignRegular_of_strongSignChanges_mulVec_le,
    strongSignChanges_mulVec_le_of_isStrictlySignRegular⟩

end TheoremA

/-! ### 4. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete `3 × 3` non-vacuity witness for the variation-diminishing characterization: there
exists a real `3 × 3` matrix that is strictly sign-regular with alternating sign pattern
`(1, -1, 1)`, not totally positive, and satisfies `S⁺(A x) ≤ S⁻(x)` for all nonzero
`x : Fin 3 → ℝ`. -/
theorem exists_isStrictlySignRegularWith_alt_strongSignChanges_mulVec_le_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧
      ¬ A.IsTotallyPositive ∧
      A.IsStrictlySignRegular ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  obtain ⟨A, hSSR, hnotTP⟩ := exists_isStrictlySignRegularWith_alt_finThree
  exact ⟨A, hSSR, hnotTP, hSSR.isStrictlySignRegular,
    (isStrictlySignRegular_iff_strongSignChanges_mulVec_le A).mpr hSSR.isStrictlySignRegular⟩

/-- Concrete rectangular `2 × 3` (`m < n`) non-vacuity witness for the variation-diminishing
characterization: there exists a real `2 × 3` matrix that is strictly sign-regular with alternating
sign pattern `(1, -1)`, not totally positive, and satisfies `S⁺(A x) ≤ S⁻(x)` for all nonzero
`x : Fin 3 → ℝ`. -/
theorem exists_isStrictlySignRegularWith_alt_strongSignChanges_mulVec_le_finTwoThree :
    ∃ A : Matrix (Fin 2) (Fin 3) ℝ,
      A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) ∧
      ¬ A.IsTotallyPositive ∧
      A.IsStrictlySignRegular ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 → strongSignChanges (A *ᵥ x) ≤ weakSignChanges x := by
  obtain ⟨B, hB, _⟩ := exists_isStrictlySignRegularWith_alt_finThree
  let A : Matrix (Fin 2) (Fin 3) ℝ := B.submatrix (Fin.castAdd 1) id
  have hSSR : A.IsStrictlySignRegularWith (fun k ↦ (-1) ^ (k - 1)) :=
    hB.submatrix (Fin.strictMono_castAdd 1) strictMono_id
  have hnotTP : ¬ A.IsTotallyPositive := fun hTP ↦ by
    have hneg := hSSR.pairMinor_sign (show (0 : Fin 2) < 1 by decide)
      (show (0 : Fin 3) < 1 by decide)
    have hpos := hTP.pairMinor_pos (show (0 : Fin 2) < 1 by decide)
      (show (0 : Fin 3) < 1 by decide)
    norm_num at hneg
    linarith
  exact ⟨A, hSSR, hnotTP, hSSR.isStrictlySignRegular,
    (isStrictlySignRegular_iff_strongSignChanges_mulVec_le A).mpr hSSR.isStrictlySignRegular⟩

end Witnesses

end Papers.arxiv_2307_11822
