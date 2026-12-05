module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2301_01179.Quadtree

import Mathlib.Tactic

/-!
# Source Moments, M2M and L2L Shift Operators, and S2L Orientation Symmetries

Formalization of the polynomial moment and local-expansion algebra of the axisymmetric Fast
Multipole Method from Sections 2.1 and 2.2 of Michael J. Carley, *A Fast Multipole Method for
axisymmetric domains* (`arXiv:2301.01179`). Throughout both the upward `M2M` shift and downward
`L2L` shift, center displacements follow `Δ = c_p - c_c` (parent center minus child center), so
`(r_s - c_p.1) = (r_s - c_c.1) - Δr` and `(p.1 - c_p.1) = (p.1 - c_c.1) - Δr` both expand with
powers `(-Δr)^q (-Δz)^u` and zero algebraic truncation error.

## Main declarations

- **Source moments and multipole expansion**: `Papers.arxiv_2301_01179.sourceMoments`,
  `Papers.arxiv_2301_01179.sourceMoments_biUnion`, `Papers.arxiv_2301_01179.evalMultipole`,
  `Papers.arxiv_2301_01179.evalMultipole_eq_sum_total_deg`,
  `Papers.arxiv_2301_01179.evalMultipole_sourceMoments`.
- **Upward pass `M2M` shift**: `Papers.arxiv_2301_01179.m2mShift`,
  `Papers.arxiv_2301_01179.m2mShift_zero_delta`,
  `Papers.arxiv_2301_01179.m2mShift_m2mShift`,
  `Papers.arxiv_2301_01179.m2mShift_eq_sourceMoments`,
  `Papers.arxiv_2301_01179.m2mShift_sum_children`,
  `Papers.arxiv_2301_01179.m2mShift_sum_childBoxes`.
- **Local expansion and downward pass `L2L` shift**: `Papers.arxiv_2301_01179.evalLocal`,
  `Papers.arxiv_2301_01179.evalLocal_eq_sum_total_deg`, `Papers.arxiv_2301_01179.l2lShift`,
  `Papers.arxiv_2301_01179.l2lShift_zero_delta`, `Papers.arxiv_2301_01179.l2lShift_l2lShift`,
  `Papers.arxiv_2301_01179.evalLocal_l2lShift`,
  `Papers.arxiv_2301_01179.evalLocal_l2lShift_boxCenter`.
- **Downward pass `S2L` operators and orientation symmetries**: `Papers.arxiv_2301_01179.s2lFO`,
  `Papers.arxiv_2301_01179.s2lBO`, `Papers.arxiv_2301_01179.s2lFI`,
  `Papers.arxiv_2301_01179.s2lBI`,
  `Papers.arxiv_2301_01179.s2lShift`, `Papers.arxiv_2301_01179.orientKernel`,
  `Papers.arxiv_2301_01179.s2lShift_eq_s2lFO_orientKernel`,
  `Papers.arxiv_2301_01179.s2lShift_eq_s2lFO_of_symm`,
  `Papers.arxiv_2301_01179.evalLocal_s2lFO_sourceMoments`,
  `Papers.arxiv_2301_01179.evalLocal_s2lShift_sourceMoments`,
  `Papers.arxiv_2301_01179.evalTrivariateTaylor`,
  `Papers.arxiv_2301_01179.evalLocal_s2lFO_trunc_eq_trivariateTaylor`,
  `Papers.arxiv_2301_01179.concrete_order2_fmm_shift_witness`.

## Source correspondence

Corresponds to `carley2023.tex` (`arXiv:2301.01179`):
- Section 2.1 (, lines 383–545):
  (`evalTrivariateTaylor`),  (`evalMultipole`,
  `evalMultipole_sourceMoments`),  (`sourceMoments`,
  `sourceMoments_biUnion`),  (`m2mShift`, `m2mShift_eq_sourceMoments`,
  `m2mShift_sum_children`),  (`evalLocal`,
  `evalLocal_eq_sum_total_deg`),  (`s2lFO`,
  `evalLocal_s2lFO_sourceMoments`), and  (`l2lShift`,
  `evalLocal_l2lShift`).
- Section 2.2 (, lines 597–643): `FO`/`BO`/`FI`/`BI` `S2L`
  operators (`s2lFO`, `s2lBO`, `s2lFI`, `s2lBI`), quadrant dispatcher (`s2lShift`), and
  four-quadrant symmetry reduction (`s2lShift_eq_s2lFO_orientKernel`, `s2lShift_eq_s2lFO_of_symm`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open PaperLib

/-! ### Private combinatorial and summation helpers -/

section Helpers

private lemma sum_mul_sum {α β : Type*} (s : Finset α) (t : Finset β) (f : α → ℂ) (g : β → ℂ) :
    (∑ a ∈ s, f a) * (∑ b ∈ t, g b) = ∑ a ∈ s, ∑ b ∈ t, f a * g b := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

private lemma sum_triangle_eq_sum_antidiagonal (M : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - k), f k l) =
      ∑ m ∈ Finset.range (M + 1), ∑ kl ∈ Finset.antidiagonal m, f kl.1 kl.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, (p.1, p.2)⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ h
    rcases Prod.mk.inj (congrArg Sigma.snd h) with ⟨rfl, rfl⟩; rfl
  · rintro ⟨m, ⟨k, l⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
    refine ⟨⟨k, l⟩, ?_, by dsimp only; rw [hp.2]⟩
    simp only [Finset.mem_sigma, Finset.mem_range]; omega

private lemma sum_tetra_reassoc (K : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1 - a),
      ∑ c ∈ Finset.range (K + 1 - (a + b)), ∑ d ∈ Finset.range (K + 1 - (a + b + c)),
        F a b c d) =
    ∑ ab' ∈ Finset.range (K + 1), ∑ cd' ∈ Finset.range (K + 1 - ab'),
      ∑ a ∈ Finset.range (ab' + 1), ∑ b ∈ Finset.range (cd' + 1),
        F a b (ab' - a) (cd' - b) := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2.2.1, x.2.1 + x.2.2.2, x.1, x.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ h
    have hp := congrArg (fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2)) h
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨hac, hbd, rfl, rfl⟩
    obtain rfl : c₁ = c₂ := by omega
    obtain rfl : d₁ = d₂ := by omega
    rfl
  · rintro ⟨ab', cd', a, b⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨a, b, ab' - a, cd' - b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · dsimp only; rw [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)]
  · rintro ⟨a, b, c, d⟩ _; dsimp only; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

private noncomputable def m2mShift1D (a : ℂ) (f : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (i + 1), (Nat.choose i q : ℂ) * a ^ q * f (i - q)

private lemma m2mShift1D_zero_delta (f : ℕ → ℂ) (i : ℕ) : m2mShift1D 0 f i = f i := by
  rw [m2mShift1D, Finset.sum_eq_single 0]
  · simp
  · intro q _ hq; simp [zero_pow hq]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos i))).elim

private lemma m2mShift1D_linear_sum {α : Type*} (s : Finset α) (a : ℂ) (g : α → ℕ → ℂ) (i : ℕ) :
    m2mShift1D a (fun k ↦ ∑ x ∈ s, g x k) i = ∑ x ∈ s, m2mShift1D a (g x) i := by
  simp only [m2mShift1D, Finset.mul_sum]; exact Finset.sum_comm

private lemma m2mShift1D_const_mul (a c : ℂ) (f : ℕ → ℂ) (i : ℕ) :
    m2mShift1D a (fun k ↦ c * f k) i = c * m2mShift1D a f i := by
  simp only [m2mShift1D, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma m2mShift1D_pow (a z : ℂ) (i : ℕ) :
    m2mShift1D a (fun k ↦ z ^ k) i = (z + a) ^ i := by
  rw [m2mShift1D, add_comm z a, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma m2mShift1D_comp (a₁ a₂ : ℂ) (f : ℕ → ℂ) (i : ℕ) :
    m2mShift1D a₂ (m2mShift1D a₁ f) i = m2mShift1D (a₁ + a₂) f i := by
  simp only [m2mShift1D, Finset.mul_sum]
  conv_rhs =>
    arg 2; ext q
    rw [add_comm a₁ a₂, add_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨q₂, q₁⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rintro ⟨q₂, q₁⟩ _ ⟨q₂', q₁'⟩ _ h
    have hp := congrArg (fun s ↦ (s.1, s.2)) h
    simp only [Prod.mk.injEq] at hp; rcases hp with ⟨hq, rfl⟩
    obtain rfl : q₁ = q₁' := by omega
    rfl
  · rintro ⟨q, q₂⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨q₂, q - q₂⟩, ?_, by dsimp only; rw [Nat.add_sub_of_le (by omega)]⟩
    simp only [Finset.mem_sigma, Finset.mem_range]; omega
  · rintro ⟨q₂, q₁⟩ _; dsimp only
    have hchoose_nat :
        i.choose q₂ * (i - q₂).choose q₁ = i.choose (q₂ + q₁) * (q₂ + q₁).choose q₂ := by
      have hcm := (Nat.choose_mul (n := i) (Nat.le_add_right q₂ q₁)).symm
      rwa [Nat.add_sub_cancel_left] at hcm
    have hchoose : (i.choose q₂ : ℂ) * ((i - q₂).choose q₁ : ℂ) =
        (i.choose (q₂ + q₁) : ℂ) * ((q₂ + q₁).choose q₂ : ℂ) := by exact_mod_cast hchoose_nat
    rw [Nat.add_sub_cancel_left, Nat.sub_sub]
    linear_combination a₂ ^ q₂ * a₁ ^ q₁ * f (i - (q₂ + q₁)) * hchoose

private lemma choose_add_mul_choose_add (i q₁ q₂ : ℕ) :
    (i + q₂).choose q₂ * (i + q₂ + q₁).choose q₁ =
      (i + (q₁ + q₂)).choose (q₁ + q₂) * (q₁ + q₂).choose q₂ := by
  have hcm := Nat.choose_mul (n := i + (q₁ + q₂)) (Nat.le_add_right i q₂)
  have h1 : (i + (q₁ + q₂)).choose (i + q₂) = (i + q₂ + q₁).choose q₁ := by
    rw [show i + (q₁ + q₂) = (i + q₂) + q₁ by omega, Nat.choose_symm_add]
  have h2 : (i + q₂).choose i = (i + q₂).choose q₂ := by
    rw [add_comm i q₂, Nat.choose_symm_add, add_comm q₂ i]
  have h3 : (i + (q₁ + q₂)).choose i = (i + (q₁ + q₂)).choose (q₁ + q₂) := by
    rw [add_comm i (q₁ + q₂), Nat.choose_symm_add, add_comm (q₁ + q₂) i]
  rw [h1, h2, h3, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hcm
  exact (mul_comm _ _).trans hcm

private lemma neg_add_pow_eq_sum_choose (d₁ d₂ : ℝ) (q : ℕ) :
    ((-(d₁ + d₂) : ℝ) : ℂ) ^ q = ∑ q₂ ∈ Finset.range (q + 1),
      ((q.choose q₂ : ℝ) : ℂ) * ((-d₂ : ℝ) : ℂ) ^ q₂ * ((-d₁ : ℝ) : ℂ) ^ (q - q₂) := by
  rw [show ((-(d₁ + d₂) : ℝ) : ℂ) = ((-d₂ : ℝ) : ℂ) + ((-d₁ : ℝ) : ℂ) by push_cast; ring, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_natCast]; ring

private lemma sub_pow_eq_sum_choose (x c_c c_p : ℝ) (k : ℕ) :
    ((x - c_p : ℝ) : ℂ) ^ k = ∑ i ∈ Finset.range (k + 1), ((k.choose (k - i) : ℝ) : ℂ) *
      ((x - c_c : ℝ) : ℂ) ^ i * ((-(c_p - c_c) : ℝ) : ℂ) ^ (k - i) := by
  rw [show ((x - c_p : ℝ) : ℂ) = ((x - c_c : ℝ) : ℂ) + ((-(c_p - c_c) : ℝ) : ℂ) by push_cast; ring,
    add_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  simp only [Complex.ofReal_natCast]; ring

private lemma neg_one_pow_mul_add (j l : ℕ) :
    (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + l) = (-1 : ℂ) ^ l := by
  rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

end Helpers

/-! ### Source moments and multipole far-field expansion -/

section SourceMoments

/-- Bivariate polynomial source moments `S_{i, j}^{(n)}` of a finite family of ring sources
`sources` with radial coordinates `r_s`, axial coordinates `z_s`, and mode-`n` complex Fourier
amplitudes `S_n` about the box center `c = (r_c, z_c)`. -/
noncomputable def sourceMoments {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) : ℂ :=
  ∑ q ∈ sources, S_n q * (((r_s q - c.1 : ℝ) : ℂ) ^ i * ((z_s q - c.2 : ℝ) : ℂ) ^ j)

lemma sourceMoments_def {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments sources r_s z_s S_n c i j =
      ∑ q ∈ sources, S_n q * (((r_s q - c.1 : ℝ) : ℂ) ^ i * ((z_s q - c.2 : ℝ) : ℂ) ^ j) := rfl

@[simp, grind =] theorem sourceMoments_empty {ι : Type*} (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (c : ℝ × ℝ) (i j : ℕ) : sourceMoments ∅ r_s z_s S_n c i j = 0 := by simp [sourceMoments_def]

@[simp, grind =] theorem sourceMoments_singleton {ι : Type*} (q : ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments {q} r_s z_s S_n c i j =
      S_n q * (((r_s q - c.1 : ℝ) : ℂ) ^ i * ((z_s q - c.2 : ℝ) : ℂ) ^ j) := by
  simp [sourceMoments_def]

@[simp, grind =] theorem sourceMoments_zero_zero {ι : Type*} (sources : Finset ι)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c : ℝ × ℝ) :
    sourceMoments sources r_s z_s S_n c 0 0 = ∑ q ∈ sources, S_n q := by simp [sourceMoments_def]

@[simp, grind =] theorem sourceMoments_zero_amp {ι : Type*} (sources : Finset ι)
    (r_s z_s : ι → ℝ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments sources r_s z_s 0 c i j = 0 := by simp [sourceMoments_def]

/-- Linearity of `Papers.arxiv_2301_01179.sourceMoments` under pointwise addition of source
amplitudes. -/
theorem sourceMoments_add {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S₁ S₂ : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments sources r_s z_s (fun q ↦ S₁ q + S₂ q) c i j =
      sourceMoments sources r_s z_s S₁ c i j + sourceMoments sources r_s z_s S₂ c i j := by
  simp only [sourceMoments_def, add_mul, Finset.sum_add_distrib]

/-- Linearity of `Papers.arxiv_2301_01179.sourceMoments` under complex scalar multiplication. -/
theorem sourceMoments_smul {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (α : ℂ) (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments sources r_s z_s (fun q ↦ α * S_n q) c i j =
      α * sourceMoments sources r_s z_s S_n c i j := by
  simp only [sourceMoments_def, Finset.mul_sum, mul_assoc]

/-- Additivity of `Papers.arxiv_2301_01179.sourceMoments` across two disjoint source sets. -/
theorem sourceMoments_union {ι : Type*} [DecidableEq ι] {s₁ s₂ : Finset ι}
    (hdisj : Disjoint s₁ s₂) (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments (s₁ ∪ s₂) r_s z_s S_n c i j =
      sourceMoments s₁ r_s z_s S_n c i j + sourceMoments s₂ r_s z_s S_n c i j := by
  simp only [sourceMoments_def, Finset.sum_union hdisj]

/-- Additivity of `Papers.arxiv_2301_01179.sourceMoments` over a pairwise-disjoint indexed union
of child
source sets `childIds.biUnion childSources` about a common center `c`. -/
theorem sourceMoments_biUnion {κ ι : Type*} [DecidableEq ι] (childIds : Finset κ)
    (childSources : κ → Finset ι) (hdisj : (childIds : Set κ).PairwiseDisjoint childSources)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c : ℝ × ℝ) (i j : ℕ) :
    sourceMoments (childIds.biUnion childSources) r_s z_s S_n c i j =
      ∑ b ∈ childIds, sourceMoments (childSources b) r_s z_s S_n c i j := by
  simp only [sourceMoments_def, Finset.sum_biUnion hdisj]

/-- Order-`M` far-field multipole expansion `∑_{i + j ≤ M} (-1)^j * G 0 i j * S i j` of a source
box with moments `S` evaluated against a Green's function Taylor table `G`. -/
noncomputable def evalMultipole (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
    (-1 : ℂ) ^ j * (G 0 i j : ℂ) * S i j

lemma evalMultipole_def (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) :
    evalMultipole M S G = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      (-1 : ℂ) ^ j * (G 0 i j : ℂ) * S i j := rfl

@[simp, grind =] theorem evalMultipole_zero_moments (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    evalMultipole M 0 G = 0 := by simp [evalMultipole_def]

/-- Total-degree antidiagonal form `∑_{m = 0}^M ∑_{i + j = m} (-1)^j * G 0 i j * S i j` of
`Papers.arxiv_2301_01179.evalMultipole`. -/
theorem evalMultipole_eq_sum_total_deg (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) :
    evalMultipole M S G = ∑ m ∈ Finset.range (M + 1), ∑ ij ∈ Finset.antidiagonal m,
      (-1 : ℂ) ^ ij.2 * (G 0 ij.1 ij.2 : ℂ) * S ij.1 ij.2 :=
  sum_triangle_eq_sum_antidiagonal M fun i j ↦ (-1 : ℂ) ^ j * (G 0 i j : ℂ) * S i j

/-- Evaluating the order-`M` multipole expansion on `sourceMoments sources r_s z_s S_n c` equals
the sum over `q ∈ sources` of each individual source's order-`M` far-field Taylor expansion. -/
theorem evalMultipole_sourceMoments {ι : Type*} (M : ℕ) (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (c : ℝ × ℝ) (G : ℕ → ℕ → ℕ → ℝ) :
    evalMultipole M (sourceMoments sources r_s z_s S_n c) G =
      ∑ q ∈ sources, S_n q * ∑ m ∈ Finset.range (M + 1), ∑ ij ∈ Finset.antidiagonal m,
        (-1 : ℂ) ^ ij.2 * (G 0 ij.1 ij.2 : ℂ) *
          (((r_s q - c.1 : ℝ) : ℂ) ^ ij.1 * ((z_s q - c.2 : ℝ) : ℂ) ^ ij.2) := by
  rw [evalMultipole_eq_sum_total_deg]
  simp only [sourceMoments_def, Finset.mul_sum]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

end SourceMoments

/-! ### Upward pass M2M shift -/

section M2M

/-- Upward-pass child-to-parent moment shift operator (`M2M`): shifts child box moments `S'` to a
parent box center displaced by `(Δr, Δz) = (c_p.1 - c_c.1, c_p.2 - c_c.2)` (parent center minus
child center), so `(r_s - c_p.1) = (r_s - c_c.1) - Δr` produces `(-Δr)^q (-Δz)^u` identically. -/
noncomputable def m2mShift (Δr Δz : ℝ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (i + 1), ∑ u ∈ Finset.range (j + 1),
    ((Nat.choose i q : ℝ) : ℂ) * ((Nat.choose j u : ℝ) : ℂ) *
      (((-Δr : ℝ) : ℂ) ^ q * ((-Δz : ℝ) : ℂ) ^ u * S' (i - q) (j - u))

lemma m2mShift_def (Δr Δz : ℝ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift Δr Δz S' i j = ∑ q ∈ Finset.range (i + 1), ∑ u ∈ Finset.range (j + 1),
      ((Nat.choose i q : ℝ) : ℂ) * ((Nat.choose j u : ℝ) : ℂ) *
        (((-Δr : ℝ) : ℂ) ^ q * ((-Δz : ℝ) : ℂ) ^ u * S' (i - q) (j - u)) := rfl

private lemma m2mShift_eq_m2mShift1D (Δr Δz : ℝ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift Δr Δz S' i j =
      m2mShift1D ((-Δr : ℝ) : ℂ) (fun i' ↦ m2mShift1D ((-Δz : ℝ) : ℂ) (S' i') j) i := by
  simp only [m2mShift_def, m2mShift1D, Finset.mul_sum, Complex.ofReal_natCast]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem m2mShift_zero_delta (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift 0 0 S' i j = S' i j := by
  rw [m2mShift_eq_m2mShift1D]; simp [m2mShift1D_zero_delta]

@[simp, grind =] theorem m2mShift_zero (Δr Δz : ℝ) (i j : ℕ) : m2mShift Δr Δz 0 i j = 0 := by
  simp [m2mShift_def]

/-- Linearity of `Papers.arxiv_2301_01179.m2mShift` under addition of moment tables. -/
theorem m2mShift_add (Δr Δz : ℝ) (S₁ S₂ : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift Δr Δz (fun a b ↦ S₁ a b + S₂ a b) i j =
      m2mShift Δr Δz S₁ i j + m2mShift Δr Δz S₂ i j := by
  simp only [m2mShift_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `Papers.arxiv_2301_01179.m2mShift` under complex scalar multiplication. -/
theorem m2mShift_smul (Δr Δz : ℝ) (α : ℂ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift Δr Δz (fun a b ↦ α * S' a b) i j = α * m2mShift Δr Δz S' i j := by
  simp only [m2mShift_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Composition law for `Papers.arxiv_2301_01179.m2mShift`: shifting moments by `(Δr₁, Δz₁)` and
then by
`(Δr₂, Δz₂)` coincides with a single shift by `(Δr₁ + Δr₂, Δz₁ + Δz₂)`. -/
theorem m2mShift_m2mShift (Δr₁ Δz₁ Δr₂ Δz₂ : ℝ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift Δr₂ Δz₂ (m2mShift Δr₁ Δz₁ S') i j =
      m2mShift (Δr₁ + Δr₂) (Δz₁ + Δz₂) S' i j := by
  rw [m2mShift_eq_m2mShift1D, m2mShift_eq_m2mShift1D]
  have hinner : (fun i₂ ↦ m2mShift1D ((-Δz₂ : ℝ) : ℂ) (m2mShift Δr₁ Δz₁ S' i₂) j) =
      m2mShift1D ((-Δr₁ : ℝ) : ℂ)
        (fun i₁ ↦ m2mShift1D (((-(Δz₁ + Δz₂)) : ℝ) : ℂ) (S' i₁) j) := by
    ext i₂
    have hexp : m2mShift Δr₁ Δz₁ S' i₂ = fun j₂ ↦ ∑ q₁ ∈ Finset.range (i₂ + 1),
        (Nat.choose i₂ q₁ : ℂ) * ((-Δr₁ : ℝ) : ℂ) ^ q₁ *
          m2mShift1D ((-Δz₁ : ℝ) : ℂ) (S' (i₂ - q₁)) j₂ :=
      funext (m2mShift_eq_m2mShift1D Δr₁ Δz₁ S' i₂)
    rw [hexp, m2mShift1D_linear_sum]; simp only [m2mShift1D_const_mul, m2mShift1D_comp]
    rw [m2mShift1D]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; push_cast; ring
  rw [hinner, m2mShift1D_comp]; congr 1; push_cast; ring

@[simp, grind =] theorem m2mShift_neg_cancel (Δr Δz : ℝ) (S' : ℕ → ℕ → ℂ) (i j : ℕ) :
    m2mShift (-Δr) (-Δz) (m2mShift Δr Δz S') i j = S' i j := by
  rw [m2mShift_m2mShift, add_neg_cancel, add_neg_cancel, m2mShift_zero_delta]

/-- Exact binomial re-centering theorem for `Papers.arxiv_2301_01179.m2mShift`: for any child
center `c_c`
and parent center `c_p`, shifting `sourceMoments sources r_s z_s S_n c_c` by
`(Δr, Δz) = (c_p.1 - c_c.1, c_p.2 - c_c.2)` equals `sourceMoments sources r_s z_s S_n c_p`. -/
theorem m2mShift_eq_sourceMoments {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (c_c c_p : ℝ × ℝ) (i j : ℕ) :
    m2mShift (c_p.1 - c_c.1) (c_p.2 - c_c.2) (sourceMoments sources r_s z_s S_n c_c) i j =
      sourceMoments sources r_s z_s S_n c_p i j := by
  rw [m2mShift_eq_m2mShift1D]
  have hinner : (fun i' ↦ m2mShift1D ((-(c_p.2 - c_c.2) : ℝ) : ℂ)
      (sourceMoments sources r_s z_s S_n c_c i') j) =
      fun i' ↦ ∑ q ∈ sources, (S_n q * ((z_s q - c_p.2 : ℝ) : ℂ) ^ j) *
        ((r_s q - c_c.1 : ℝ) : ℂ) ^ i' := by
    ext i'
    have hfn : sourceMoments sources r_s z_s S_n c_c i' = fun j' ↦
        ∑ q ∈ sources, (S_n q * ((r_s q - c_c.1 : ℝ) : ℂ) ^ i') *
          ((z_s q - c_c.2 : ℝ) : ℂ) ^ j' := by ext j'; simp only [sourceMoments_def, mul_assoc]
    rw [hfn, m2mShift1D_linear_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [m2mShift1D_const_mul, m2mShift1D_pow,
      show ((z_s q - c_c.2 : ℝ) : ℂ) + ((-(c_p.2 - c_c.2) : ℝ) : ℂ) =
        ((z_s q - c_p.2 : ℝ) : ℂ) by push_cast; ring]; ring
  rw [hinner, m2mShift1D_linear_sum, sourceMoments_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [m2mShift1D_const_mul, m2mShift1D_pow,
    show ((r_s q - c_c.1 : ℝ) : ℂ) + ((-(c_p.1 - c_c.1) : ℝ) : ℂ) =
      ((r_s q - c_p.1 : ℝ) : ℂ) by push_cast; ring]; ring

/-- Upward-pass child-partition theorem: when `sources = childIds.biUnion childSources` is a
pairwise-disjoint partition with child centers `c_c b`, summing `M2M`-shifted child moments about
`c_p` recovers `sourceMoments sources r_s z_s S_n c_p i j`. -/
theorem m2mShift_sum_children {κ ι : Type*} [DecidableEq ι] (sources : Finset ι)
    (childIds : Finset κ) (childSources : κ → Finset ι)
    (hpart : sources = childIds.biUnion childSources)
    (hdisj : (childIds : Set κ).PairwiseDisjoint childSources)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c_c : κ → ℝ × ℝ) (c_p : ℝ × ℝ) (i j : ℕ) :
    (∑ b ∈ childIds, m2mShift (c_p.1 - (c_c b).1) (c_p.2 - (c_c b).2)
      (sourceMoments (childSources b) r_s z_s S_n (c_c b)) i j) =
      sourceMoments sources r_s z_s S_n c_p i j := by
  subst hpart; rw [sourceMoments_biUnion childIds childSources hdisj]
  exact Finset.sum_congr rfl fun b _ ↦
    m2mShift_eq_sourceMoments (childSources b) r_s z_s S_n (c_c b) c_p i j

/-- Quadtree specialization of `Papers.arxiv_2301_01179.m2mShift_sum_children` over
`b.childrenFinset`. -/
theorem m2mShift_sum_childBoxes {ι : Type*} {L : ℝ} (hL : 0 < L)
    (ℓ : ℕ) (b : Quadtree.Box ℓ) (sources : Finset ι) (r_s z_s : ι → ℝ)
    (hdom : ∀ q ∈ sources, r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) (S_n : ι → ℂ) (i j : ℕ) :
    let childSrc : Quadtree.Box (ℓ + 1) → Finset ι := fun c ↦ sources.filter fun q ↦
      (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧ assignBox L (ℓ + 1) (r_s q, z_s q) = c
    let parentSrc : Finset ι := sources.filter fun q ↦
      (r_s q ∈ Set.Icc 0 L ∧ z_s q ∈ Set.Icc 0 L) ∧ assignBox L ℓ (r_s q, z_s q) = b
    (∑ c ∈ b.childrenFinset,
      m2mShift ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
        ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2)
        (sourceMoments (childSrc c) r_s z_s S_n (boxCenter L (ℓ + 1) c)) i j) =
      sourceMoments parentSrc r_s z_s S_n (boxCenter L ℓ b) i j := by
  intro childSrc parentSrc; classical
  refine m2mShift_sum_children parentSrc b.childrenFinset childSrc ?_ ?_ r_s z_s S_n
    (boxCenter L (ℓ + 1)) (boxCenter L ℓ b) i j
  · ext q
    simp only [parentSrc, childSrc, Finset.mem_biUnion, Finset.mem_filter,
      Quadtree.mem_childrenFinset]
    constructor
    · rintro ⟨hm, hd, rfl⟩
      exact ⟨assignBox L (ℓ + 1) (r_s q, z_s q),
        parent_assignBox hL ℓ (r_s q, z_s q) hd, hm, hd, rfl⟩
    · rintro ⟨_, rfl, hm, hd, rfl⟩
      exact ⟨hm, hdom q hm, (parent_assignBox hL ℓ (r_s q, z_s q) hd).symm⟩
  · intro c₁ _ c₂ _ hne; change Disjoint (childSrc c₁) (childSrc c₂)
    rw [Finset.disjoint_left]; intro q hq₁ hq₂
    simp only [childSrc, Finset.mem_filter] at hq₁ hq₂
    exact hne (hq₁.2.2.symm.trans hq₂.2.2)

end M2M

/-! ### Local polynomial expansion and downward pass L2L shift -/

section LocalAndL2L

/-- Evaluates an order-`M` bivariate local polynomial expansion `Φ` centered at `c` at `p`. -/
noncomputable def evalLocal (M : ℕ) (Φ : ℕ → ℕ → ℂ) (c p : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - k),
    Φ k l * (((p.1 - c.1 : ℝ) : ℂ) ^ k * ((p.2 - c.2 : ℝ) : ℂ) ^ l)

lemma evalLocal_def (M : ℕ) (Φ : ℕ → ℕ → ℂ) (c p : ℝ × ℝ) :
    evalLocal M Φ c p = ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - k),
      Φ k l * (((p.1 - c.1 : ℝ) : ℂ) ^ k * ((p.2 - c.2 : ℝ) : ℂ) ^ l) := rfl

@[simp, grind =] theorem evalLocal_center (M : ℕ) (Φ : ℕ → ℕ → ℂ) (c : ℝ × ℝ) :
    evalLocal M Φ c c = Φ 0 0 := by
  rw [evalLocal_def, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, Finset.sum_eq_single 0]
    · simp
    · intro l _ hl; simp [zero_pow hl]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos M))).elim
  · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [zero_pow hk]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos M))).elim

@[simp, grind =] theorem evalLocal_zero (M : ℕ) (c p : ℝ × ℝ) : evalLocal M 0 c p = 0 := by
  simp [evalLocal_def]

/-- Linearity of `Papers.arxiv_2301_01179.evalLocal` under addition of local coefficient tables.
-/
theorem evalLocal_add (M : ℕ) (Φ₁ Φ₂ : ℕ → ℕ → ℂ) (c p : ℝ × ℝ) :
    evalLocal M (fun k l ↦ Φ₁ k l + Φ₂ k l) c p =
      evalLocal M Φ₁ c p + evalLocal M Φ₂ c p := by
  simp only [evalLocal_def, add_mul, Finset.sum_add_distrib]

/-- Linearity of `Papers.arxiv_2301_01179.evalLocal` under complex scalar multiplication. -/
theorem evalLocal_smul (M : ℕ) (α : ℂ) (Φ : ℕ → ℕ → ℂ) (c p : ℝ × ℝ) :
    evalLocal M (fun k l ↦ α * Φ k l) c p = α * evalLocal M Φ c p := by
  simp only [evalLocal_def, Finset.mul_sum, mul_assoc]

/-- Linearity of `Papers.arxiv_2301_01179.evalLocal` across a finite sum of local coefficient
tables. -/
theorem evalLocal_sum {α : Type*} (s : Finset α) (M : ℕ) (Φ : α → ℕ → ℕ → ℂ) (c p : ℝ × ℝ) :
    evalLocal M (fun k l ↦ ∑ x ∈ s, Φ x k l) c p = ∑ x ∈ s, evalLocal M (Φ x) c p := by
  simp only [evalLocal_def, Finset.sum_mul]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  exact Finset.sum_comm

/-- Total-degree antidiagonal form `∑_{m = 0}^M ∑_{k + l = m}` of
`Papers.arxiv_2301_01179.evalLocal`. -/
theorem evalLocal_eq_sum_total_deg (M : ℕ) (Φ : ℕ → ℕ → ℂ) (c p : ℝ × ℝ) :
    evalLocal M Φ c p = ∑ m ∈ Finset.range (M + 1), ∑ kl ∈ Finset.antidiagonal m,
      Φ kl.1 kl.2 * (((p.1 - c.1 : ℝ) : ℂ) ^ kl.1 * ((p.2 - c.2 : ℝ) : ℂ) ^ kl.2) :=
  sum_triangle_eq_sum_antidiagonal M
    fun k l ↦ Φ k l * (((p.1 - c.1 : ℝ) : ℂ) ^ k * ((p.2 - c.2 : ℝ) : ℂ) ^ l)

/-- Downward-pass parent-to-child local shift operator (`L2L`): re-centers an order-`M` parent
local expansion `Φ'` to a child box center with `(Δr, Δz) = (c_p.1 - c_c.1, c_p.2 - c_c.2)`
(parent center minus child center), summing over `(q, u)` with `i + j + q + u ≤ M`. -/
noncomputable def l2lShift (M : ℕ) (Δr Δz : ℝ) (Φ' : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (M + 1 - (i + j)), ∑ u ∈ Finset.range (M + 1 - (i + j + q)),
    ((Nat.choose (i + q) q : ℝ) : ℂ) * ((Nat.choose (j + u) u : ℝ) : ℂ) *
      (((-Δr : ℝ) : ℂ) ^ q * ((-Δz : ℝ) : ℂ) ^ u * Φ' (i + q) (j + u))

lemma l2lShift_def (M : ℕ) (Δr Δz : ℝ) (Φ' : ℕ → ℕ → ℂ) (i j : ℕ) :
    l2lShift M Δr Δz Φ' i j =
      ∑ q ∈ Finset.range (M + 1 - (i + j)), ∑ u ∈ Finset.range (M + 1 - (i + j + q)),
        ((Nat.choose (i + q) q : ℝ) : ℂ) * ((Nat.choose (j + u) u : ℝ) : ℂ) *
          (((-Δr : ℝ) : ℂ) ^ q * ((-Δz : ℝ) : ℂ) ^ u * Φ' (i + q) (j + u)) := rfl

@[simp, grind =] theorem l2lShift_of_gt {M i j : ℕ} (h : M < i + j) (Δr Δz : ℝ)
    (Φ' : ℕ → ℕ → ℂ) : l2lShift M Δr Δz Φ' i j = 0 := by
  rw [l2lShift_def, show M + 1 - (i + j) = 0 by omega]; simp

/-- At `(Δr, Δz) = (0, 0)`, `l2lShift` is the identity for `i + j ≤ M` and `0` above `M`. -/
@[simp, grind =] theorem l2lShift_zero_delta (M : ℕ) (Φ' : ℕ → ℕ → ℂ) (i j : ℕ) :
    l2lShift M 0 0 Φ' i j = if i + j ≤ M then Φ' i j else 0 := by
  split_ifs with hij
  · rw [l2lShift_def, Finset.sum_eq_single 0]
    · rw [Nat.add_zero, Finset.sum_eq_single 0]
      · simp
      · intro u _ hu; simp [zero_pow hu]
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
    · intro q _ hq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [zero_pow hq]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  · exact l2lShift_of_gt (by omega) 0 0 Φ'

/-- Within total degree `i + j ≤ M`, `l2lShift M 0 0 Φ' i j = Φ' i j`. -/
theorem l2lShift_zero_delta_of_le {M i j : ℕ} (hij : i + j ≤ M) (Φ' : ℕ → ℕ → ℂ) :
    l2lShift M 0 0 Φ' i j = Φ' i j := by simp [hij]

@[simp, grind =] theorem l2lShift_zero (M : ℕ) (Δr Δz : ℝ) (i j : ℕ) :
    l2lShift M Δr Δz 0 i j = 0 := by simp [l2lShift_def]

/-- Linearity of `Papers.arxiv_2301_01179.l2lShift` under addition of local coefficient tables. -/
theorem l2lShift_add (M : ℕ) (Δr Δz : ℝ) (Φ₁ Φ₂ : ℕ → ℕ → ℂ) (i j : ℕ) :
    l2lShift M Δr Δz (fun a b ↦ Φ₁ a b + Φ₂ a b) i j =
      l2lShift M Δr Δz Φ₁ i j + l2lShift M Δr Δz Φ₂ i j := by
  simp only [l2lShift_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `Papers.arxiv_2301_01179.l2lShift` under complex scalar multiplication. -/
theorem l2lShift_smul (M : ℕ) (Δr Δz : ℝ) (α : ℂ) (Φ' : ℕ → ℕ → ℂ) (i j : ℕ) :
    l2lShift M Δr Δz (fun a b ↦ α * Φ' a b) i j = α * l2lShift M Δr Δz Φ' i j := by
  simp only [l2lShift_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Composition law for `Papers.arxiv_2301_01179.l2lShift`: shifting an order-`M` local expansion
by
`(Δr₁, Δz₁)` and then by `(Δr₂, Δz₂)` coincides unconditionally with shifting once by
`(Δr₁ + Δr₂, Δz₁ + Δz₂)`. -/
theorem l2lShift_l2lShift (M : ℕ) (Δr₁ Δz₁ Δr₂ Δz₂ : ℝ) (Φ' : ℕ → ℕ → ℂ) (i j : ℕ) :
    l2lShift M Δr₂ Δz₂ (l2lShift M Δr₁ Δz₁ Φ') i j =
      l2lShift M (Δr₁ + Δr₂) (Δz₁ + Δz₂) Φ' i j := by
  by_cases hij : i + j ≤ M
  · set K : ℕ := M - (i + j)
    have hK₀ : M + 1 - (i + j) = K + 1 := by omega
    have hlhs : l2lShift M Δr₂ Δz₂ (l2lShift M Δr₁ Δz₁ Φ') i j =
        ∑ q₂ ∈ Finset.range (K + 1), ∑ u₂ ∈ Finset.range (K + 1 - q₂),
          ∑ q₁ ∈ Finset.range (K + 1 - (q₂ + u₂)), ∑ u₁ ∈ Finset.range (K + 1 - (q₂ + u₂ + q₁)),
            ((Nat.choose (i + q₂) q₂ : ℝ) : ℂ) * ((Nat.choose (j + u₂) u₂ : ℝ) : ℂ) *
              ((Nat.choose (i + q₂ + q₁) q₁ : ℝ) : ℂ) * ((Nat.choose (j + u₂ + u₁) u₁ : ℝ) : ℂ) *
              ((-Δr₂ : ℝ) : ℂ) ^ q₂ * ((-Δr₁ : ℝ) : ℂ) ^ q₁ *
              ((-Δz₂ : ℝ) : ℂ) ^ u₂ * ((-Δz₁ : ℝ) : ℂ) ^ u₁ *
              Φ' (i + (q₂ + q₁)) (j + (u₂ + u₁)) := by
      simp only [l2lShift_def, Finset.mul_sum]; rw [hK₀]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [show M + 1 - (i + j + q₂) = K + 1 - q₂ by omega]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [show M + 1 - (i + q₂ + (j + u₂)) = K + 1 - (q₂ + u₂) by omega]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [show M + 1 - (i + q₂ + (j + u₂) + q₁) = K + 1 - (q₂ + u₂ + q₁) by omega]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Nat.add_assoc i q₂ q₁, Nat.add_assoc j u₂ u₁]; ring
    rw [hlhs, sum_tetra_reassoc K, l2lShift_def, hK₀]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show M + 1 - (i + j + q) = K + 1 - q by omega]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [neg_add_pow_eq_sum_choose Δr₁ Δr₂ q, neg_add_pow_eq_sum_choose Δz₁ Δz₂ u, sum_mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ ↦ Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
    have hq₂_le : q₂ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq₂)
    have hu₂_le : u₂ ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₂)
    have hci : ((Nat.choose (i + q₂) q₂ : ℝ) : ℂ) *
        ((Nat.choose (i + q₂ + (q - q₂)) (q - q₂) : ℝ) : ℂ) =
        ((Nat.choose (i + q) q : ℝ) : ℂ) * ((q.choose q₂ : ℝ) : ℂ) := by
      have hnat := choose_add_mul_choose_add i (q - q₂) q₂
      rw [Nat.sub_add_cancel hq₂_le] at hnat; exact_mod_cast hnat
    have hcj : ((Nat.choose (j + u₂) u₂ : ℝ) : ℂ) *
        ((Nat.choose (j + u₂ + (u - u₂)) (u - u₂) : ℝ) : ℂ) =
        ((Nat.choose (j + u) u : ℝ) : ℂ) * ((u.choose u₂ : ℝ) : ℂ) := by
      have hnat := choose_add_mul_choose_add j (u - u₂) u₂
      rw [Nat.sub_add_cancel hu₂_le] at hnat; exact_mod_cast hnat
    rw [Nat.add_sub_of_le hq₂_le, Nat.add_sub_of_le hu₂_le]
    linear_combination
      ((Nat.choose (j + u₂) u₂ : ℝ) : ℂ) * ((Nat.choose (j + u₂ + (u - u₂)) (u - u₂) : ℝ) : ℂ) *
        ((-Δr₂ : ℝ) : ℂ) ^ q₂ * ((-Δr₁ : ℝ) : ℂ) ^ (q - q₂) *
        ((-Δz₂ : ℝ) : ℂ) ^ u₂ * ((-Δz₁ : ℝ) : ℂ) ^ (u - u₂) * Φ' (i + q) (j + u) * hci +
      ((Nat.choose (i + q) q : ℝ) : ℂ) * ((q.choose q₂ : ℝ) : ℂ) *
        ((-Δr₂ : ℝ) : ℂ) ^ q₂ * ((-Δr₁ : ℝ) : ℂ) ^ (q - q₂) *
        ((-Δz₂ : ℝ) : ℂ) ^ u₂ * ((-Δz₁ : ℝ) : ℂ) ^ (u - u₂) * Φ' (i + q) (j + u) * hcj
  · simp [show M < i + j by omega]

/-- Shifting an order-`M` local expansion by `(Δr, Δz)` and then back by `(-Δr, -Δz)` recovers
every coefficient within total degree `i + j ≤ M`. -/
theorem l2lShift_neg_cancel {M i j : ℕ} (hij : i + j ≤ M) (Δr Δz : ℝ) (Φ' : ℕ → ℕ → ℂ) :
    l2lShift M (-Δr) (-Δz) (l2lShift M Δr Δz Φ') i j = Φ' i j := by
  rw [l2lShift_l2lShift, add_neg_cancel, add_neg_cancel, l2lShift_zero_delta_of_le hij]

/-- Exact polynomial re-centering theorem for `Papers.arxiv_2301_01179.l2lShift`: shifting parent
local
coefficients `Φ'` by `(Δr, Δz) = (c_p.1 - c_c.1, c_p.2 - c_c.2)` and evaluating about `c_c`
coincides identically with evaluating `Φ'` about `c_p`, with zero truncation error. -/
theorem evalLocal_l2lShift (M : ℕ) (c_c c_p p : ℝ × ℝ) (Φ' : ℕ → ℕ → ℂ) :
    evalLocal M (l2lShift M (c_p.1 - c_c.1) (c_p.2 - c_c.2) Φ') c_c p =
      evalLocal M Φ' c_p p := by
  simp only [evalLocal_def, l2lShift_def, Finset.sum_mul]
  rw [sum_tetra_reassoc M]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sub_pow_eq_sum_choose p.1 c_c.1 c_p.1 k, sub_pow_eq_sum_choose p.2 c_c.2 c_p.2 l,
    sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring

/-- Quadtree specialization of `Papers.arxiv_2301_01179.evalLocal_l2lShift` from parent center
`boxCenter L ℓ b` to child center `boxCenter L (ℓ + 1) c`. -/
theorem evalLocal_l2lShift_boxCenter (M : ℕ) (L : ℝ) (ℓ : ℕ) (b : Quadtree.Box ℓ)
    (c : Quadtree.Box (ℓ + 1)) (p : ℝ × ℝ) (Φ' : ℕ → ℕ → ℂ) :
    evalLocal M
      (l2lShift M ((boxCenter L ℓ b).1 - (boxCenter L (ℓ + 1) c).1)
        ((boxCenter L ℓ b).2 - (boxCenter L (ℓ + 1) c).2) Φ')
      (boxCenter L (ℓ + 1) c) p = evalLocal M Φ' (boxCenter L ℓ b) p :=
  evalLocal_l2lShift M (boxCenter L (ℓ + 1) c) (boxCenter L ℓ b) p Φ'

end LocalAndL2L

/-! ### S2L operators and FO / BO / FI / BI orientation symmetries -/

section S2L

/-- Forward-outward (`FO`) source-to-local shift operator (`r₁ ≤ r`, `z₁ ≤ z`). -/
noncomputable def s2lFO (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
    (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G k i (j + l) : ℂ)

lemma s2lFO_def (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lFO M S G k l = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G k i (j + l) : ℂ) := rfl

/-- Backward-outward (`BO`) source-to-local shift operator (`r₁ ≤ r`, `z < z₁`). -/
noncomputable def s2lBO (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
    (-1 : ℂ) ^ l * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G k i (j + l) : ℂ)

lemma s2lBO_def (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBO M S G k l = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      (-1 : ℂ) ^ l * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G k i (j + l) : ℂ) := rfl

/-- Forward-inward (`FI`) source-to-local shift operator (`r < r₁`, `z₁ ≤ z`). -/
noncomputable def s2lFI (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
    (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G i k (j + l) : ℂ)

lemma s2lFI_def (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lFI M S G k l = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G i k (j + l) : ℂ) := rfl

/-- Backward-inward (`BI`) source-to-local shift operator (`r < r₁`, `z < z₁`). -/
noncomputable def s2lBI (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
    (-1 : ℂ) ^ l * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G i k (j + l) : ℂ)

lemma s2lBI_def (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBI M S G k l = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
      (-1 : ℂ) ^ l * ((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G i k (j + l) : ℂ) := rfl

@[simp, grind =] theorem s2lFO_zero_zero (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) :
    s2lFO M S G 0 0 = evalMultipole M S G := by
  simp only [s2lFO_def, evalMultipole_def, Nat.add_zero, Nat.choose_self, Nat.cast_one,
    Complex.ofReal_one, mul_one]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem s2lFO_zero (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lFO M 0 G k l = 0 := by simp [s2lFO_def]

@[simp, grind =] theorem s2lBO_zero (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBO M 0 G k l = 0 := by simp [s2lBO_def]

@[simp, grind =] theorem s2lFI_zero (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lFI M 0 G k l = 0 := by simp [s2lFI_def]

@[simp, grind =] theorem s2lBI_zero (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBI M 0 G k l = 0 := by simp [s2lBI_def]

/-- Axial parity reduction: `s2lBO` on `G` equals `s2lFO` on `fun a b m ↦ (-1)^m * G a b m`. -/
theorem s2lBO_eq_s2lFO (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBO M S G k l = s2lFO M S (fun a b m ↦ (-1 : ℝ) ^ m * G a b m) k l := by
  simp only [s2lBO_def, s2lFO_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination
    -((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G k i (j + l) : ℂ) * neg_one_pow_mul_add j l

/-- Radial swap reduction: `s2lFI` on `G` equals `s2lFO` on `fun a b m ↦ G b a m`. -/
theorem s2lFI_eq_s2lFO (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lFI M S G k l = s2lFO M S (fun a b m ↦ G b a m) k l := rfl

/-- Combined radial swap and axial parity reduction: `s2lBI` on `G` equals `s2lFO` on
`fun a b m ↦ (-1)^m * G b a m`. -/
theorem s2lBI_eq_s2lFO (M : ℕ) (S : ℕ → ℕ → ℂ) (G : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lBI M S G k l = s2lFO M S (fun a b m ↦ (-1 : ℝ) ^ m * G b a m) k l := by
  simp only [s2lBI_def, s2lFO_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination
    -((Nat.choose (j + l) j : ℝ) : ℂ) * S i j * (G i k (j + l) : ℂ) * neg_one_pow_mul_add j l

/-- Canonical four-quadrant `S2L` dispatcher selecting `s2lFO`, `s2lBO`, `s2lFI`, or `s2lBI`
according to the relative positions of target `(r, z)` and source `(r₁, z₁)` from a single
canonical derivative table `G_canon` evaluated at `(max r r₁, min r r₁, |z - z₁|)`. -/
noncomputable def s2lShift (M : ℕ) (r z r₁ z₁ : ℝ) (S : ℕ → ℕ → ℂ)
    (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) : ℂ :=
  if r₁ ≤ r then
    if z₁ ≤ z then s2lFO M S G_canon k l else s2lBO M S G_canon k l
  else
    if z₁ ≤ z then s2lFI M S G_canon k l else s2lBI M S G_canon k l

lemma s2lShift_def (M : ℕ) (r z r₁ z₁ : ℝ) (S : ℕ → ℕ → ℂ)
    (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l =
      if r₁ ≤ r then
        if z₁ ≤ z then s2lFO M S G_canon k l else s2lBO M S G_canon k l
      else
        if z₁ ≤ z then s2lFI M S G_canon k l else s2lBI M S G_canon k l := rfl

@[simp, grind =] theorem s2lShift_zero (M : ℕ) (r z r₁ z₁ : ℝ) (G_canon : ℕ → ℕ → ℕ → ℝ)
    (k l : ℕ) : s2lShift M r z r₁ z₁ 0 G_canon k l = 0 := by
  rw [s2lShift_def]; split_ifs <;> simp

theorem s2lShift_of_le_of_le {r z r₁ z₁ : ℝ} (hr : r₁ ≤ r) (hz : z₁ ≤ z)
    (M : ℕ) (S : ℕ → ℕ → ℂ) (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l = s2lFO M S G_canon k l := by simp [s2lShift_def, hr, hz]

theorem s2lShift_of_le_of_lt {r z r₁ z₁ : ℝ} (hr : r₁ ≤ r) (hz : z < z₁)
    (M : ℕ) (S : ℕ → ℕ → ℂ) (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l = s2lBO M S G_canon k l := by
  simp [s2lShift_def, hr, not_le_of_gt hz]

theorem s2lShift_of_lt_of_le {r z r₁ z₁ : ℝ} (hr : r < r₁) (hz : z₁ ≤ z)
    (M : ℕ) (S : ℕ → ℕ → ℂ) (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l = s2lFI M S G_canon k l := by
  simp [s2lShift_def, not_le_of_gt hr, hz]

theorem s2lShift_of_lt_of_lt {r z r₁ z₁ : ℝ} (hr : r < r₁) (hz : z < z₁)
    (M : ℕ) (S : ℕ → ℕ → ℂ) (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l = s2lBI M S G_canon k l := by
  simp [s2lShift_def, not_le_of_gt hr, not_le_of_gt hz]

/-- Oriented Green's function Taylor table reconstructed from `G_canon` across all four quadrants
by radial index swap when `r < r₁` and axial parity `(-1)^m` when `z < z₁`. -/
noncomputable def orientKernel (r z r₁ z₁ : ℝ) (G_canon : ℕ → ℕ → ℕ → ℝ) (a b m : ℕ) : ℝ :=
  if r₁ ≤ r then
    if z₁ ≤ z then G_canon a b m else (-1 : ℝ) ^ m * G_canon a b m
  else
    if z₁ ≤ z then G_canon b a m else (-1 : ℝ) ^ m * G_canon b a m

lemma orientKernel_def (r z r₁ z₁ : ℝ) (G_canon : ℕ → ℕ → ℕ → ℝ) (a b m : ℕ) :
    orientKernel r z r₁ z₁ G_canon a b m =
      if r₁ ≤ r then
        if z₁ ≤ z then G_canon a b m else (-1 : ℝ) ^ m * G_canon a b m
      else
        if z₁ ≤ z then G_canon b a m else (-1 : ℝ) ^ m * G_canon b a m := rfl

@[simp, grind =] theorem orientKernel_zero (r z r₁ z₁ : ℝ) (a b m : ℕ) :
    orientKernel r z r₁ z₁ 0 a b m = 0 := by rw [orientKernel_def]; split_ifs <;> simp

/-- Unconditional four-quadrant orientation equivalence: `s2lShift` across `FO`, `BO`, `FI`, and
`BI` coincides identically with `s2lFO` on `orientKernel r z r₁ z₁ G_canon`. -/
theorem s2lShift_eq_s2lFO_orientKernel (M : ℕ) (r z r₁ z₁ : ℝ) (S : ℕ → ℕ → ℂ)
    (G_canon : ℕ → ℕ → ℕ → ℝ) (k l : ℕ) :
    s2lShift M r z r₁ z₁ S G_canon k l = s2lFO M S (orientKernel r z r₁ z₁ G_canon) k l := by
  by_cases hr : r₁ ≤ r <;> by_cases hz : z₁ ≤ z
  · have hG : orientKernel r z r₁ z₁ G_canon = G_canon := by
      ext a b m; simp only [orientKernel_def, hr, hz, ↓reduceIte]
    simp only [s2lShift_def, hr, hz, ↓reduceIte, hG]
  · have hG : orientKernel r z r₁ z₁ G_canon = fun a b m ↦ (-1 : ℝ) ^ m * G_canon a b m := by
      ext a b m; simp only [orientKernel_def, hr, hz, ↓reduceIte]
    simp only [s2lShift_def, hr, hz, ↓reduceIte, hG, ← s2lBO_eq_s2lFO]
  · have hG : orientKernel r z r₁ z₁ G_canon = fun a b m ↦ G_canon b a m := by
      ext a b m; simp only [orientKernel_def, hr, hz, ↓reduceIte]
    simp only [s2lShift_def, hr, hz, ↓reduceIte, hG, ← s2lFI_eq_s2lFO]
  · have hG : orientKernel r z r₁ z₁ G_canon = fun a b m ↦ (-1 : ℝ) ^ m * G_canon b a m := by
      ext a b m; simp only [orientKernel_def, hr, hz, ↓reduceIte]
    simp only [s2lShift_def, hr, hz, ↓reduceIte, hG, ← s2lBI_eq_s2lFO]

/-- Four-quadrant orientation equivalence theorem for symmetric Green's function Taylor tables:
if `K` satisfies radial swap symmetry when `r < r₁` and axial parity `(-1)^m` when `z < z₁`, then
`s2lShift` on `K (max r r₁) (min r r₁) |z - z₁|` equals `s2lFO` on `K r r₁ (z - z₁)` everywhere. -/
theorem s2lShift_eq_s2lFO_of_symm (M : ℕ) (r z r₁ z₁ : ℝ) (S : ℕ → ℕ → ℂ)
    (K : ℝ → ℝ → ℝ → ℕ → ℕ → ℕ → ℝ)
    (hswap : r < r₁ → ∀ a b m, K r r₁ |z - z₁| a b m = K r₁ r |z - z₁| b a m)
    (hparity : z < z₁ → ∀ a b m, K r r₁ (z - z₁) a b m = (-1 : ℝ) ^ m * K r r₁ |z - z₁| a b m)
    (k l : ℕ) :
    s2lShift M r z r₁ z₁ S (K (max r r₁) (min r r₁) |z - z₁|) k l =
      s2lFO M S (K r r₁ (z - z₁)) k l := by
  rw [s2lShift_eq_s2lFO_orientKernel]
  have hK : orientKernel r z r₁ z₁ (K (max r r₁) (min r r₁) |z - z₁|) = K r r₁ (z - z₁) := by
    ext a b m
    by_cases hr : r₁ ≤ r <;> by_cases hz : z₁ ≤ z <;>
      simp only [orientKernel_def, hr, hz, ↓reduceIte]
    · rw [max_eq_left hr, min_eq_right hr, abs_of_nonneg (sub_nonneg.mpr hz)]
    · rw [max_eq_left hr, min_eq_right hr, ← hparity (not_le.mp hz) a b m]
    · have hr' : r < r₁ := not_le.mp hr
      rw [max_eq_right hr'.le, min_eq_left hr'.le, ← hswap hr' a b m,
        abs_of_nonneg (sub_nonneg.mpr hz)]
    · have hr' : r < r₁ := not_le.mp hr
      rw [max_eq_right hr'.le, min_eq_left hr'.le, ← hswap hr' a b m,
        ← hparity (not_le.mp hz) a b m]
  rw [hK]

/-- `S2L` polynomial re-expansion identity: evaluating the order-`M` local polynomial produced by
`s2lFO` from `sourceMoments sources r_s z_s S_n c_src` against `G_actual` equals the multi-source
double Taylor polynomial over `q ∈ sources` and bi-degree `(k + l ≤ M, i + j ≤ M)`. -/
theorem evalLocal_s2lFO_sourceMoments {ι : Type*} (M : ℕ) (sources : Finset ι)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c_src c_tgt p_tgt : ℝ × ℝ) (G_actual : ℕ → ℕ → ℕ → ℝ) :
    evalLocal M (s2lFO M (sourceMoments sources r_s z_s S_n c_src) G_actual) c_tgt p_tgt =
      ∑ q ∈ sources, S_n q *
        ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - k),
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
            (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * (G_actual k i (j + l) : ℂ) *
              (((p_tgt.1 - c_tgt.1 : ℝ) : ℂ) ^ k * ((p_tgt.2 - c_tgt.2 : ℝ) : ℂ) ^ l *
                ((r_s q - c_src.1 : ℝ) : ℂ) ^ i * ((z_s q - c_src.2 : ℝ) : ℂ) ^ j) := by
  have hS : s2lFO M (sourceMoments sources r_s z_s S_n c_src) G_actual =
      fun k l ↦ ∑ q ∈ sources, S_n q *
        ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
          (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) * (G_actual k i (j + l) : ℂ) *
            (((r_s q - c_src.1 : ℝ) : ℂ) ^ i * ((z_s q - c_src.2 : ℝ) : ℂ) ^ j) := by
    ext k l; simp only [s2lFO_def, sourceMoments_def, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS, evalLocal_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [evalLocal_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Four-quadrant `S2L` polynomial re-expansion identity combining
`Papers.arxiv_2301_01179.s2lShift_eq_s2lFO_orientKernel` and
`Papers.arxiv_2301_01179.evalLocal_s2lFO_sourceMoments`. -/
theorem evalLocal_s2lShift_sourceMoments {ι : Type*} (M : ℕ) (sources : Finset ι)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c_src c_tgt p_tgt : ℝ × ℝ) (G_canon : ℕ → ℕ → ℕ → ℝ) :
    evalLocal M
      (s2lShift M c_tgt.1 c_tgt.2 c_src.1 c_src.2
        (sourceMoments sources r_s z_s S_n c_src) G_canon) c_tgt p_tgt =
      ∑ q ∈ sources, S_n q *
        ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1 - k),
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i),
            (-1 : ℂ) ^ j * ((Nat.choose (j + l) j : ℝ) : ℂ) *
              (orientKernel c_tgt.1 c_tgt.2 c_src.1 c_src.2 G_canon k i (j + l) : ℂ) *
              (((p_tgt.1 - c_tgt.1 : ℝ) : ℂ) ^ k * ((p_tgt.2 - c_tgt.2 : ℝ) : ℂ) ^ l *
                ((r_s q - c_src.1 : ℝ) : ℂ) ^ i * ((z_s q - c_src.2 : ℝ) : ℂ) ^ j) := by
  have hshift :
      s2lShift M c_tgt.1 c_tgt.2 c_src.1 c_src.2
        (sourceMoments sources r_s z_s S_n c_src) G_canon =
      s2lFO M (sourceMoments sources r_s z_s S_n c_src)
        (orientKernel c_tgt.1 c_tgt.2 c_src.1 c_src.2 G_canon) :=
    funext fun k ↦ funext fun l ↦
      s2lShift_eq_s2lFO_orientKernel M c_tgt.1 c_tgt.2 c_src.1 c_src.2 _ G_canon k l
  rw [hshift]; exact evalLocal_s2lFO_sourceMoments M sources r_s z_s S_n c_src c_tgt p_tgt _

/-- Order-`M` trivariate Green's function Taylor polynomial
`∑_{k + i + m ≤ M} G k i m * Δr^k * Δr₁^i * Δx^m` about `(r, r₁, z - z₁)`. -/
noncomputable def evalTrivariateTaylor (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1 - k),
    ∑ m ∈ Finset.range (M + 1 - (k + i)),
      (G k i m : ℂ) * (((Δr : ℝ) : ℂ) ^ k * ((Δr₁ : ℝ) : ℂ) ^ i * ((Δx : ℝ) : ℂ) ^ m)

lemma evalTrivariateTaylor_def (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    evalTrivariateTaylor M G Δr Δr₁ Δx =
      ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1 - k),
        ∑ m ∈ Finset.range (M + 1 - (k + i)),
          (G k i m : ℂ) * (((Δr : ℝ) : ℂ) ^ k * ((Δr₁ : ℝ) : ℂ) ^ i * ((Δx : ℝ) : ℂ) ^ m) := rfl

@[simp, grind =] theorem evalTrivariateTaylor_zero_table (M : ℕ) (Δr Δr₁ Δx : ℝ) :
    evalTrivariateTaylor M 0 Δr Δr₁ Δx = 0 := by simp [evalTrivariateTaylor_def]

/-- Exact binomial synthesis of `evalLocal` and `s2lFO` into the multi-source order-`M` trivariate
Taylor expansion when `G` is truncated to total degree `k + i + m ≤ M`. -/
theorem evalLocal_s2lFO_trunc_eq_trivariateTaylor {ι : Type*} (M : ℕ) (sources : Finset ι)
    (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (c_src c_tgt p_tgt : ℝ × ℝ) (G : ℕ → ℕ → ℕ → ℝ) :
    evalLocal M
      (s2lFO M (sourceMoments sources r_s z_s S_n c_src)
        (fun k i m ↦ if k + i + m ≤ M then G k i m else 0)) c_tgt p_tgt =
      ∑ q ∈ sources, S_n q *
        evalTrivariateTaylor M G (p_tgt.1 - c_tgt.1) (r_s q - c_src.1)
          ((p_tgt.2 - c_tgt.2) - (z_s q - c_src.2)) := by
  rw [evalLocal_s2lFO_sourceMoments]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  set dr_t : ℂ := ((p_tgt.1 - c_tgt.1 : ℝ) : ℂ)
  set dz_t : ℂ := ((p_tgt.2 - c_tgt.2 : ℝ) : ℂ)
  set dr_s : ℂ := ((r_s q - c_src.1 : ℝ) : ℂ)
  set dz_s : ℂ := ((z_s q - c_src.2 : ℝ) : ℂ)
  have hrhs : evalTrivariateTaylor M G (p_tgt.1 - c_tgt.1) (r_s q - c_src.1)
      ((p_tgt.2 - c_tgt.2) - (z_s q - c_src.2)) =
      ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1 - k),
        ∑ m ∈ Finset.range (M + 1 - (k + i)), ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * ((m.choose j : ℝ) : ℂ) * (G k i m : ℂ) *
            (dr_t ^ k * dz_t ^ (m - j) * dr_s ^ i * dz_s ^ j) := by
    rw [evalTrivariateTaylor_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (((p_tgt.2 - c_tgt.2) - (z_s q - c_src.2) : ℝ) : ℂ) = (-dz_s) + dz_t by
      simp only [dz_t, dz_s]; push_cast; ring, add_pow]
    simp only [dr_t, dr_s, Finset.mul_sum, Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (-dz_s) ^ j = (-1 : ℂ) ^ j * dz_s ^ j by rw [← mul_pow]; ring]; ring
  rw [hrhs]; simp only [Finset.sum_sigma']
  trans ∑ x ∈ ((Finset.range (M + 1)).sigma fun k ↦ (Finset.range (M + 1 - k)).sigma fun _ ↦
        (Finset.range (M + 1)).sigma fun i ↦ Finset.range (M + 1 - i)).filter
        (fun x ↦ x.1 + x.2.2.1 + (x.2.2.2 + x.2.1) ≤ M),
      (-1 : ℂ) ^ x.2.2.2 * ((Nat.choose (x.2.2.2 + x.2.1) x.2.2.2 : ℝ) : ℂ) *
        (G x.1 x.2.2.1 (x.2.2.2 + x.2.1) : ℂ) *
        (dr_t ^ x.1 * dz_t ^ x.2.1 * dr_s ^ x.2.2.1 * dz_s ^ x.2.2.2)
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  · refine Finset.sum_bij (fun x _ ↦ ⟨x.1, x.2.2.1, x.2.2.2 + x.2.1, x.2.2.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, l, i, j⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
    · rintro ⟨k₁, l₁, i₁, j₁⟩ _ ⟨k₂, l₂, i₂, j₂⟩ _ h
      have hp := congrArg (fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2)) h
      simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl, hjl, rfl⟩
      obtain rfl : l₁ = l₂ := by omega
      rfl
    · rintro ⟨k, i, m, j⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_range] at hy
      refine ⟨⟨k, m - j, i, j⟩, ?_, by dsimp only; rw [Nat.add_sub_of_le (by omega)]⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega
    · rintro ⟨k, l, i, j⟩ _; dsimp only; rw [Nat.add_sub_cancel_left]

end S2L

/-! ### Concrete intended-domain non-vacuity check -/

section NonVacuity

/-- Concrete order-`M = 2` non-vacuity witness on `[0, 8] × [0, 8]` verifying child-to-parent
moment shifting, four-quadrant `S2L` orientation symmetry on `K r r₁ x a b m = r^a * r₁^b * x^m`,
and downward `L2L` polynomial re-centering with nonzero evaluated field. -/
theorem concrete_order2_fmm_shift_witness :
    let b_src : Quadtree.Box 2 := (⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ : Quadtree.Box _)
    let b_tgt : Quadtree.Box 2 := (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Quadtree.Box _)
    let c_tgt : Quadtree.Box 3 := (⟨⟨5, by decide⟩, ⟨4, by decide⟩⟩ : Quadtree.Box _)
    let sources : Finset (Fin 2) := Finset.univ
    let r_s : Fin 2 → ℝ := fun q ↦ if q = 0 then 1 / 4 else 7 / 4
    let z_s : Fin 2 → ℝ := fun q ↦ if q = 0 then 3 / 4 else 5 / 4
    let S_n : Fin 2 → ℂ := fun q ↦ if q = 0 then 1 + 2 * Complex.I else 3 - Complex.I
    let K : ℝ → ℝ → ℝ → ℕ → ℕ → ℕ → ℝ := fun r r₁ x a b m ↦ r ^ a * r₁ ^ b * x ^ m
    let S_parent : ℕ → ℕ → ℂ := sourceMoments sources r_s z_s S_n (boxCenter 8 2 b_src)
    let Φ_parent : ℕ → ℕ → ℂ :=
      s2lShift 2 (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 b_tgt).2
        (boxCenter 8 2 b_src).1 (boxCenter 8 2 b_src).2 S_parent
        (K (max (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 b_src).1)
          (min (boxCenter 8 2 b_tgt).1 (boxCenter 8 2 b_src).1)
          |(boxCenter 8 2 b_tgt).2 - (boxCenter 8 2 b_src).2|)
    let p_eval : ℝ × ℝ := (23 / 4, 17 / 4)
    S_parent 1 1 ≠ 0 ∧
      (∀ r z r₁ z₁ k l,
        s2lShift 2 r z r₁ z₁ S_parent (K (max r r₁) (min r r₁) |z - z₁|) k l =
          s2lFO 2 S_parent (K r r₁ (z - z₁)) k l) ∧
      evalLocal 2
        (l2lShift 2 ((boxCenter 8 2 b_tgt).1 - (boxCenter 8 3 c_tgt).1)
          ((boxCenter 8 2 b_tgt).2 - (boxCenter 8 3 c_tgt).2) Φ_parent)
        (boxCenter 8 3 c_tgt) p_eval = evalLocal 2 Φ_parent (boxCenter 8 2 b_tgt) p_eval ∧
      evalLocal 2 Φ_parent (boxCenter 8 2 b_tgt) p_eval ≠ 0 := by
  intro b_src b_tgt c_tgt sources r_s z_s S_n K S_parent Φ_parent p_eval
  have hc_src : boxCenter 8 2 b_src = (1, 1) := by
    ext <;> simp [b_src, boxCenter_fst, boxCenter_snd, boxWidth_def] <;> norm_num
  have hc_tgt : boxCenter 8 2 b_tgt = (5, 5) := by
    ext <;> simp [b_tgt, boxCenter_fst, boxCenter_snd, boxWidth_def] <;> norm_num
  have hS11 : S_parent 1 1 ≠ 0 := by
    simp only [S_parent, hc_src, sources, sourceMoments_def, Fin.sum_univ_two, Fin.isValue,
      r_s, z_s, S_n]; intro h; have hre := congrArg Complex.re h; norm_num at hre
  have hsymm : ∀ r z r₁ z₁ k l,
      s2lShift 2 r z r₁ z₁ S_parent (K (max r r₁) (min r r₁) |z - z₁|) k l =
        s2lFO 2 S_parent (K r r₁ (z - z₁)) k l := fun r z r₁ z₁ k l ↦
    s2lShift_eq_s2lFO_of_symm 2 r z r₁ z₁ S_parent K
      (fun _ _ _ _ ↦ by dsimp only [K]; ring)
      (fun hz _ _ _ ↦ by
        dsimp only [K]; rw [abs_of_neg (sub_neg.mpr hz),
          show z - z₁ = (-1 : ℝ) * -(z - z₁) by ring, mul_pow]; ring) k l
  have hval_ne : evalLocal 2 Φ_parent (boxCenter 8 2 b_tgt) p_eval ≠ 0 := by
    have hΦ : Φ_parent = s2lFO 2 S_parent (K 5 1 (5 - 1)) := by
      ext k l; dsimp only [Φ_parent]; rw [hc_tgt, hc_src]; exact hsymm 5 5 1 1 k l
    rw [hΦ]; dsimp only [S_parent]; rw [evalLocal_s2lFO_sourceMoments]
    simp only [hc_src, hc_tgt, sources, p_eval, r_s, z_s, S_n, K, Fin.sum_univ_two, Fin.isValue,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    intro h; have hre := congrArg Complex.re h; norm_num [Nat.choose] at hre
  exact ⟨hS11, hsymm, evalLocal_l2lShift_boxCenter 2 8 2 b_tgt c_tgt p_eval Φ_parent, hval_ne⟩

end NonVacuity

end Papers.arxiv_2301_01179
