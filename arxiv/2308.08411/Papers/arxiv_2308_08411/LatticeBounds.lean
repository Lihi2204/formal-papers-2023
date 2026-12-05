module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2308_08411.Interactions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Dyadic Lattice Shells and Arithmetic Divisor Bounds

Canonical lattice-point counting definitions on `EuclideanSpace ℝ (Fin d)` together with the
elementary divisor growth bound $d(n) \le C_\delta n^\delta$ and Gaussian-integer sum-of-two-squares
representation bound needed for the dispersive lattice counting estimates in Section 3.1.2
(`\label{sec:counting}`) of Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic Scaling
Paradigm*, `arXiv:2308.08411`.

## Main declarations

* `Papers.«arxiv-2308.08411».toEuclid`, `Papers.«arxiv-2308.08411».japaneseBracket`,
  `Papers.«arxiv-2308.08411».latticeCube`, `Papers.«arxiv-2308.08411».dyadicShell`.
* `Papers.«arxiv-2308.08411».waveDiffCount`, `Papers.«arxiv-2308.08411».waveSumCount`,
  `Papers.«arxiv-2308.08411».nlsDiffCount`, `Papers.«arxiv-2308.08411».nlsSumCount`.
* `Papers.«arxiv-2308.08411».nat_divisors_card_le_rpow`,
  `Papers.«arxiv-2308.08411».card_sq_add_sq_eq_le`.

## Source correspondence

* Section 3.1.2 (`\label{sec:counting}`): `toEuclid`, `japaneseBracket`, `dyadicShell`,
  `waveDiffCount`, `waveSumCount`, `nlsDiffCount`, `nlsSumCount`,
  `nat_divisors_card_le_rpow`, `card_sq_add_sq_eq_le`.
-/

@[expose] public section

namespace Papers.arxiv_2308_08411

/-! ### Canonical Lattice and Dyadic Shell Definitions -/

/-- Canonical embedding of an integer lattice vector $v \in \mathbb{Z}^d$ into the real Euclidean
Hilbert space `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toEuclid {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

theorem toEuclid_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (toEuclid v).ofLp i = (v i : ℝ) := rfl

/-- Exact Euclidean norm squared $\|v\|^2 = \sum_{i=1}^d v_i^2$ in $\mathbb{R}$. -/
theorem norm_toEuclid_sq {d : ℕ} (v : Fin d → ℤ) :
    ‖toEuclid v‖ ^ 2 = ∑ i : Fin d, (v i : ℝ) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, toEuclid]

/-- Japanese bracket $\langle v \rangle = (1 + |v|^2)^{1/2}$ on $\mathbb{Z}^d$. -/
noncomputable def japaneseBracket {d : ℕ} (v : Fin d → ℤ) : ℝ :=
  Real.sqrt (1 + ‖toEuclid v‖ ^ 2)

theorem japaneseBracket_def {d : ℕ} (v : Fin d → ℤ) :
    japaneseBracket v = Real.sqrt (1 + ‖toEuclid v‖ ^ 2) := rfl

theorem one_le_japaneseBracket {d : ℕ} (v : Fin d → ℤ) : 1 ≤ japaneseBracket v := by
  rw [japaneseBracket_def]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖toEuclid v‖])

/-- Finite coordinate cube $[-B, B]^d \subset \mathbb{Z}^d$ of radius $B \in \mathbb{N}$. -/
def latticeCube (d B : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)

theorem latticeCube_def (d B : ℕ) :
    latticeCube d B = Fintype.piFinset fun _ ↦ Finset.Icc (-(B : ℤ)) (B : ℤ) := rfl

theorem card_latticeCube (d B : ℕ) : (latticeCube d B).card = (2 * B + 1) ^ d := by
  simp only [latticeCube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

/-- Dyadic frequency annulus $\{n \in \mathbb{Z}^d : N / 2 \le |n| \le 2 N\}$ at dyadic scale
$N \ge 1$. -/
noncomputable def dyadicShell (d : ℕ) (N : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (latticeCube d (Nat.ceil (2 * N))).filter fun n ↦
    N / 2 ≤ ‖toEuclid n‖ ∧ ‖toEuclid n‖ ≤ 2 * N

theorem mem_dyadicShell_iff {d : ℕ} {N : ℝ} {n : Fin d → ℤ} :
    n ∈ dyadicShell d N ↔ N / 2 ≤ ‖toEuclid n‖ ∧ ‖toEuclid n‖ ≤ 2 * N := by
  classical
  simp only [dyadicShell, Finset.mem_filter, latticeCube, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hi : |(n i : ℝ)| ≤ ‖toEuclid n‖ := by
    simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) i
  have hceil : (2 * N : ℝ) ≤ (Nat.ceil (2 * N) : ℤ) := by exact_mod_cast Nat.le_ceil (2 * N)
  have habs : |(n i : ℝ)| ≤ (Nat.ceil (2 * N) : ℤ) := hi.trans (h.2.trans hceil)
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

theorem card_dyadicShell_le {d : ℕ} {N : ℝ} (hN : 1 ≤ N) :
    ((dyadicShell d N).card : ℝ) ≤ (7 * N) ^ d := by
  classical
  have hsub : (dyadicShell d N).card ≤ (latticeCube d (Nat.ceil (2 * N))).card :=
    Finset.card_filter_le _ _
  rw [card_latticeCube] at hsub
  have hceil : (Nat.ceil (2 * N) : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hbase : ((2 * Nat.ceil (2 * N) + 1 : ℕ) : ℝ) ≤ 7 * N := by
    push_cast; linarith
  calc ((dyadicShell d N).card : ℝ)
      ≤ ((2 * Nat.ceil (2 * N) + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hsub
    _ ≤ (7 * N) ^ d := pow_le_pow_left₀ (by positivity) hbase d

/-- Lattice count
$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ |\langle a + n \rangle - \langle n \rangle - m| \le 1\}$
for the wave difference phase. -/
noncomputable def waveDiffCount (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) : ℕ := by
  classical
  exact ((dyadicShell d N).filter fun n ↦
    |japaneseBracket (a + n) - japaneseBracket n - (m : ℝ)| ≤ 1).card

/-- Lattice count
$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ |\langle a + n \rangle + \langle n \rangle - m| \le 1\}$
for the wave sum phase. -/
noncomputable def waveSumCount (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) : ℕ := by
  classical
  exact ((dyadicShell d N).filter fun n ↦
    |japaneseBracket (a + n) + japaneseBracket n - (m : ℝ)| ≤ 1).card

/-- Lattice count
$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ \big||a + n|^2 - |n|^2 - m\big| \le 1\}$
for the Schrödinger difference phase. -/
noncomputable def nlsDiffCount (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) : ℕ := by
  classical
  exact ((dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1).card

/-- Lattice count
$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ \big||a + n|^2 + |n|^2 - m\big| \le 1\}$
for the Schrödinger sum phase. -/
noncomputable def nlsSumCount (d : ℕ) (N : ℝ) (a : Fin d → ℤ) (m : ℤ) : ℕ := by
  classical
  exact ((dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1).card

/-! ### Elementary Divisor Growth Bound -/

private lemma card_divisors_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp only [Nat.coprime_zero_left] at hcop; subst hcop; simp
  by_cases hb : b = 0
  · subst hb; simp only [Nat.coprime_zero_right] at hcop; subst hcop; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have heq : (a * b).divisors = (a.divisors ×ˢ b.divisors).image fun p ↦ p.1 * p.2 := by
    ext d
    simp only [Nat.mem_divisors, ne_eq, hab, not_false_eq_true, and_true, Finset.mem_image,
      Finset.mem_product, ha, hb]
    constructor
    · intro hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ⟨Nat.gcd_dvd_right d a, Nat.gcd_dvd_right d b⟩, ?_⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hab (zero_dvd_iff.mp hd)
      have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
      have hdiv_b : d / Nat.gcd d a ∣ b := by
        have hcop_div : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        refine hcop_div.dvd_of_dvd_mul_left ?_
        apply Nat.dvd_of_mul_dvd_mul_right hg_pos
        calc (d / Nat.gcd d a) * Nat.gcd d a
            = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
          _ ∣ a * b := hd
          _ = ((a / Nat.gcd d a) * Nat.gcd d a) * b := by
                rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d a)]
          _ = (a / Nat.gcd d a) * b * Nat.gcd d a := by ring
      have hdiv_g : d / Nat.gcd d a ∣ Nat.gcd d b :=
        Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) hdiv_b
      apply Nat.dvd_antisymm
      · have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
        exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      · calc d = Nat.gcd d a * (d / Nat.gcd d a) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
          _ ∣ Nat.gcd d a * Nat.gcd d b := Nat.mul_dvd_mul_left _ hdiv_g
    · rintro ⟨⟨d₁, d₂⟩, ⟨hd₁, hd₂⟩, rfl⟩
      exact Nat.mul_dvd_mul hd₁ hd₂
  rw [heq, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ hmul
  dsimp only at hmul
  simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
  have hcop1 : Nat.Coprime x₁ y₂ := hcop.coprime_dvd_left hx₁.1.1 |>.coprime_dvd_right hx₂.2.1
  have hcop2 : Nat.Coprime x₂ y₁ := hcop.coprime_dvd_left hx₂.1.1 |>.coprime_dvd_right hx₁.2.1
  have hx12 : x₁ ∣ x₂ := hcop1.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right x₁ y₁)
  have hx21 : x₂ ∣ x₁ := hcop2.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right x₂ y₂)
  obtain rfl := Nat.dvd_antisymm hx12 hx21
  have hx0 : x₁ ≠ 0 := by rintro rfl; exact ha (zero_dvd_iff.mp hx₁.1.1)
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) hmul)

private lemma divisor_prime_pow_bound {δ : ℝ} (hδ : 0 < δ) {p k : ℕ} (hp : p.Prime) :
    ((p ^ k).divisors.card : ℝ) ≤
      (if p < Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1 then max 1 (((2 : ℝ) ^ δ - 1)⁻¹) else 1) *
        ((p ^ k : ℕ) : ℝ) ^ δ := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow_rpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    push_cast
    rw [← Real.rpow_natCast ((p : ℝ) ^ δ) k, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow_rpow]
  split_ifs with hlt
  · have h2d : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
    have hη : (0 : ℝ) < (2 : ℝ) ^ δ - 1 := sub_pos.mpr h2d
    have hbern : 1 + (k : ℝ) * ((2 : ℝ) ^ δ - 1) ≤ ((2 : ℝ) ^ δ) ^ k := by
      have h : 1 + (k : ℝ) * ((2 : ℝ) ^ δ - 1) ≤ (1 + ((2 : ℝ) ^ δ - 1)) ^ k :=
        one_add_mul_le_pow (by linarith) k
      simpa [add_sub_cancel] using h
    have hlin : ((k + 1 : ℕ) : ℝ) ≤
        max 1 (((2 : ℝ) ^ δ - 1)⁻¹) * (1 + (k : ℝ) * ((2 : ℝ) ^ δ - 1)) := by
      push_cast
      have hk1 : (1 : ℝ) ≤ max 1 (((2 : ℝ) ^ δ - 1)⁻¹) * 1 := by
        linarith [le_max_left (1 : ℝ) (((2 : ℝ) ^ δ - 1)⁻¹)]
      have hk2 : (k : ℝ) ≤ max 1 (((2 : ℝ) ^ δ - 1)⁻¹) * ((k : ℝ) * ((2 : ℝ) ^ δ - 1)) := by
        calc (k : ℝ) = (k : ℝ) * (((2 : ℝ) ^ δ - 1)⁻¹ * ((2 : ℝ) ^ δ - 1)) := by
              rw [inv_mul_cancel₀ (ne_of_gt hη), mul_one]
          _ ≤ (k : ℝ) * (max 1 (((2 : ℝ) ^ δ - 1)⁻¹) * ((2 : ℝ) ^ δ - 1)) := by
              gcongr; exact le_max_right _ _
          _ = max 1 (((2 : ℝ) ^ δ - 1)⁻¹) * ((k : ℝ) * ((2 : ℝ) ^ δ - 1)) := by ring
      linarith
    have hpow2 : ((2 : ℝ) ^ δ) ^ k ≤ ((p : ℝ) ^ δ) ^ k :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp_two hδ.le) k
    exact hlin.trans (mul_le_mul_of_nonneg_left (hbern.trans hpow2) (by positivity))
  · push Not at hlt
    have hceil : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
      have h1 : (Nat.ceil ((2 : ℝ) ^ (1 / δ)) : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast Nat.le_of_succ_le hlt
      exact (Nat.le_ceil _).trans h1
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h := Real.rpow_le_rpow (by positivity) hceil hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h
    have h2k_nat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_nat
    rw [one_mul]
    exact h2k.trans (pow_le_pow_left₀ (by norm_num) h2le k)

/-- Elementary polynomial-growth bound $\#M.\mathrm{divisors} \le C_\delta M^\delta$ for every
$\delta > 0$ and all $M \ge 1$. -/
theorem nat_divisors_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ((M.divisors.card : ℝ)) ≤ C * (M : ℝ) ^ δ := by
  let B := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  let c := max (1 : ℝ) (((2 : ℝ) ^ δ - 1)⁻¹)
  have hc_ge : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by positivity
  refine ⟨c ^ B, pow_pos hc_pos B, fun M hM ↦ ?_⟩
  have hstrong : ∀ N : ℕ, 1 ≤ N →
      ((N.divisors.card : ℝ)) ≤
        c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ N)).card * (N : ℝ) ^ δ := by
    intro N hN
    induction N using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [one_le_pow₀ hc_ge]
    | prime_pow p k hp hk =>
      have hstep := divisor_prime_pow_bound hδ (p := p) (k := k) hp
      split_ifs at hstep with hlt
      · have hdvd : p ∈ (Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ p ^ k) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt, hp, dvd_pow_self p (Nat.ne_of_gt hk)⟩
        have hcard1 : 1 ≤ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ p ^ k)).card :=
          Finset.card_pos.mpr ⟨p, hdvd⟩
        have hc_le : c ≤ c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ p ^ k)).card :=
          le_self_pow₀ hc_ge (by omega)
        exact hstep.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
      · have hc_ge1 : 1 ≤ c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ p ^ k)).card :=
          one_le_pow₀ hc_ge
        exact hstep.trans (mul_le_mul_of_nonneg_right hc_ge1 (by positivity))
    | coprime a b ha hb hcop iha ihb =>
      rw [card_divisors_coprime_mul hcop, Nat.cast_mul]
      have hmul :=
        mul_le_mul (iha (le_of_lt ha)) (ihb (le_of_lt hb)) (by positivity) (by positivity)
      have hdisj : Disjoint ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a))
          ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)) := by
        rw [Finset.disjoint_left]
        intro q hqa hqb
        simp only [Finset.mem_filter] at hqa hqb
        exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hqa.2.1, hqa.2.2, hqb.2.2⟩ hcop
      have hunion : ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a)) ∪
          ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)) ⊆
          (Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a * b) := by
        intro q hq
        simp only [Finset.mem_union, Finset.mem_filter] at hq ⊢
        rcases hq with ⟨hr, hqp, hda⟩ | ⟨hr, hqp, hdb⟩
        · exact ⟨hr, hqp, dvd_mul_of_dvd_left hda b⟩
        · exact ⟨hr, hqp, dvd_mul_of_dvd_right hdb a⟩
      have hcard_le : ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a)).card +
          ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)).card ≤
          ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a * b)).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion
      have hpow_le : c ^ (((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a)).card +
          ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)).card) ≤
          c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a * b)).card :=
        pow_le_pow_right₀ hc_ge hcard_le
      calc ((a.divisors.card : ℝ) * (b.divisors.card : ℝ))
          ≤ (c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a)).card * (a : ℝ) ^ δ) *
              (c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)).card * (b : ℝ) ^ δ) := hmul
        _ = c ^ (((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a)).card +
              ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ b)).card) *
              ((a : ℝ) * (b : ℝ)) ^ δ := by
            rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ c ^ ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ a * b)).card *
              ((a * b : ℕ) : ℝ) ^ δ := by
            push_cast
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hsubB : ((Finset.range B).filter (fun q ↦ q.Prime ∧ q ∣ M)).card ≤ B := by
    simpa using Finset.card_filter_le (Finset.range B) (fun q ↦ q.Prime ∧ q ∣ M)
  exact (hstrong M hM).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc_ge hsubB) (by positivity))

/-! ### Gaussian-Integer Sum-of-Two-Squares Divisor Bound -/

private lemma gaussianInt_unit_mem (u : (GaussianInt)ˣ) :
    (u : GaussianInt) ∈ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) := by
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit
  have hdef : (u : GaussianInt).re * (u : GaussianInt).re +
      (u : GaussianInt).im * (u : GaussianInt).im = 1 := by
    simpa [Zsqrtd.norm_def] using hnorm
  have hre0 : 0 ≤ (u : GaussianInt).re * (u : GaussianInt).re := mul_self_nonneg _
  have him0 : 0 ≤ (u : GaussianInt).im * (u : GaussianInt).im := mul_self_nonneg _
  have hre_cases : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by
    have h1 : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
      constructor <;> nlinarith
    omega
  have him_cases : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by
    have h1 : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
      constructor <;> nlinarith
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Zsqrtd.ext_iff]
  rcases hre_cases with hr | hr | hr <;> rcases him_cases with hi | hi | hi <;>
    simp_all

private lemma multiset_powerset_add_card_le {α : Type*} [DecidableEq α] (s t : Multiset α) :
    (s + t).powerset.toFinset.card ≤ s.powerset.toFinset.card * t.powerset.toFinset.card := by
  have hsub : (s + t).powerset.toFinset ⊆
      (s.powerset.toFinset ×ˢ t.powerset.toFinset).image fun p ↦ p.1 + p.2 := by
    intro f hf
    rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count] at hf
    refine Finset.mem_image.mpr ⟨(f ∩ s, f - s), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Multiset.mem_toFinset, Multiset.mem_powerset]
      exact Multiset.inter_le_right
    · rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
      intro x
      have hx := hf x
      simp only [Multiset.count_sub, Multiset.count_add] at hx ⊢
      omega
    · ext x
      have hx := hf x
      simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub] at hx ⊢
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma multiset_powerset_nsmul_le_of_card_le_two {α : Type*} [DecidableEq α]
    (s : Multiset α) (hs : s.card ≤ 2) (k : ℕ) :
    (k • s).powerset.toFinset.card ≤ (k + 1) ^ 2 := by
  have hsingleton : ∀ a : α, (k • ({a} : Multiset α)).powerset.toFinset.card ≤ k + 1 := by
    intro a
    have hsub : (k • ({a} : Multiset α)).powerset.toFinset ⊆
        (Finset.range (k + 1)).image fun j ↦ Multiset.replicate j a := by
      intro f hf
      rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.nsmul_singleton] at hf
      have hcard : f.card ≤ k := by simpa using Multiset.card_le_card hf
      refine Finset.mem_image.mpr ⟨f.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), ?_⟩
      exact (Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦
        Multiset.eq_of_mem_replicate (Multiset.subset_of_le hf hx)⟩).symm
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  induction s using Multiset.induction_on with
  | empty =>
    simp only [nsmul_zero, Multiset.powerset_zero, Multiset.toFinset_singleton,
      Finset.card_singleton]
    exact Nat.one_le_pow 2 (k + 1) (by omega)
  | @cons a t _ =>
    simp only [Multiset.card_cons] at hs
    have ht : t.card ≤ 1 := by omega
    have hsplit : k • (a ::ₘ t) = k • ({a} : Multiset α) + k • t := by
      rw [← Multiset.singleton_add, nsmul_add]
    rw [hsplit]
    refine (multiset_powerset_add_card_le _ _).trans ?_
    have ha := hsingleton a
    have hb : (k • t).powerset.toFinset.card ≤ k + 1 := by
      induction t using Multiset.induction_on with
      | empty => simp
      | @cons b u _ =>
        simp only [Multiset.card_cons] at ht
        have hu : u = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hu
        exact hsingleton b
    calc (k • ({a} : Multiset α)).powerset.toFinset.card * (k • t).powerset.toFinset.card
        ≤ (k + 1) * (k + 1) := Nat.mul_le_mul ha hb
      _ = (k + 1) ^ 2 := by ring

private lemma gaussianInt_factors'_one :
    Associates.factors' (1 : GaussianInt) = 0 := by
  apply WithTop.coe_eq_coe.mp
  rw [← Associates.factors_mk (1 : GaussianInt) one_ne_zero, Associates.mk_one,
    Associates.factors_one]
  rfl

private lemma gaussianInt_factors'_mul {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    Associates.factors' (a * b) = Associates.factors' a + Associates.factors' b := by
  apply WithTop.coe_eq_coe.mp
  rw [← Associates.factors_mk (a * b) (mul_ne_zero ha hb), ← Associates.mk_mul_mk,
    Associates.factors_mul, Associates.factors_mk a ha, Associates.factors_mk b hb]
  rfl

private lemma gaussianInt_factors'_pow {a : GaussianInt} (ha : a ≠ 0) (k : ℕ) :
    Associates.factors' (a ^ k) = k • Associates.factors' a := by
  induction k with
  | zero => simp [gaussianInt_factors'_one]
  | succ k ih =>
    rw [pow_succ, gaussianInt_factors'_mul (pow_ne_zero k ha) ha, ih, succ_nsmul]

private lemma gaussianInt_factors'_mono {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdvd : a ∣ b) : Associates.factors' a ≤ Associates.factors' b := by
  apply WithTop.coe_le_coe.mp
  rw [← Associates.factors_mk a ha, ← Associates.factors_mk b hb]
  exact Associates.factors_mono (Associates.mk_dvd_mk.mpr hdvd)

private lemma gaussianInt_factors'_prod_mk (z : GaussianInt) (hz : z ≠ 0) :
    Associated ((Associates.factors' z).map fun π ↦ Quotient.out π.1).prod z := by
  have hmk : Associates.mk ((Associates.factors' z).map fun π ↦ Quotient.out π.1).prod =
      Associates.mk z := by
    rw [← Associates.prod_mk, Multiset.map_map]
    have hmap : ((Associates.factors' z).map fun π ↦ Associates.mk (Quotient.out π.1)) =
        (Associates.factors' z).map fun π ↦ π.1 := by
      refine Multiset.map_congr rfl fun π _ ↦ ?_
      exact Quotient.out_eq π.1
    change ((Associates.factors' z).map fun π ↦ Associates.mk (Quotient.out π.1)).prod =
      Associates.mk z
    rw [hmap]
    have h1 := Associates.factors_prod (Associates.mk z)
    rw [Associates.factors_mk z hz] at h1
    simpa [Associates.FactorSet.prod] using h1
  exact Associates.mk_eq_mk_iff_associated.mp hmk

private lemma gaussianInt_associates_factors_powerset_card_le {M : ℕ} (hM : 1 ≤ M) :
    by classical
       exact (Associates.factors' (M : GaussianInt)).powerset.toFinset.card ≤
         (M.divisors.card) ^ 2 := by
  classical
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [gaussianInt_factors'_one]
  | prime_pow p k hp _ =>
    have hp_ne : (p : GaussianInt) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_pow,
      gaussianInt_factors'_pow hp_ne k]
    suffices hcard2 : (Associates.factors' (p : GaussianInt)).card ≤ 2 from
      multiset_powerset_nsmul_le_of_card_le_two _ hcard2 k
    let s₀ := Associates.factors' (p : GaussianInt)
    let prod₀ := (s₀.map fun π ↦ Quotient.out π.1).prod
    have hprod_assoc : Associated prod₀ (p : GaussianInt) :=
      gaussianInt_factors'_prod_mk (p : GaussianInt) hp_ne
    have hprod_dvd : prod₀ ∣ (p : GaussianInt) := hprod_assoc.dvd
    have hnorm_dvd : Zsqrtd.norm prod₀ ∣ Zsqrtd.norm (p : GaussianInt) :=
      map_dvd Zsqrtd.normMonoidHom hprod_dvd
    have hnorm_prod :
        Zsqrtd.norm prod₀ = (s₀.map fun π ↦ Zsqrtd.norm (Quotient.out π.1)).prod := by
      change Zsqrtd.normMonoidHom (s₀.map fun π ↦ Quotient.out π.1).prod = _
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    have hle_sq : (s₀.map fun π ↦ Zsqrtd.norm (Quotient.out π.1)).prod ≤ (p : ℤ) ^ 2 := by
      rw [← hnorm_prod]
      have hp2_eq : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) ^ 2 := by
        rw [Zsqrtd.norm_natCast, sq]
      rw [hp2_eq] at hnorm_dvd
      have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
        have := hp.pos; positivity
      exact Int.le_of_dvd hp2_pos hnorm_dvd
    have hge_pow : (p : ℤ) ^ s₀.card ≤
        (s₀.map fun π ↦ Zsqrtd.norm (Quotient.out π.1)).prod := by
      have hfactor : ∀ π ∈ s₀, (p : ℤ) ≤ Zsqrtd.norm (Quotient.out π.1) := by
        intro π hπ
        have hirr : Irreducible (Quotient.out π.1) :=
          Associates.irreducible_mk.mp (by simpa [Quotient.out_eq] using π.2)
        have hπ_dvd : Quotient.out π.1 ∣ (p : GaussianInt) :=
          (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨π, hπ, rfl⟩)).trans hprod_dvd
        have hπ_norm_dvd : Zsqrtd.norm (Quotient.out π.1) ∣ (p : ℤ) ^ 2 := by
          have hd := map_dvd Zsqrtd.normMonoidHom hπ_dvd
          change Zsqrtd.norm (Quotient.out π.1) ∣ Zsqrtd.norm (p : GaussianInt) at hd
          rw [Zsqrtd.norm_natCast, ← sq] at hd
          exact hd
        have hπ_nonneg : 0 ≤ Zsqrtd.norm (Quotient.out π.1) := Zsqrtd.norm_nonneg (by decide) _
        have hπ_ne_one : Zsqrtd.norm (Quotient.out π.1) ≠ 1 := by
          intro h1
          exact hirr.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by decide) _).mp h1)
        have hnat_dvd : (Zsqrtd.norm (Quotient.out π.1)).natAbs ∣ p ^ 2 := by
          have hcast : ((Zsqrtd.norm (Quotient.out π.1)).natAbs : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
            push_cast
            simp only [abs_of_nonneg hπ_nonneg]
            exact_mod_cast hπ_norm_dvd
          exact Int.ofNat_dvd.mp hcast
        obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hnat_dvd
        have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hj0' : j = 0 := by omega
          subst hj0'
          simp only [pow_zero] at hj_eq
          have : Zsqrtd.norm (Quotient.out π.1) = 1 := by
            have hcast : ((Zsqrtd.norm (Quotient.out π.1)).natAbs : ℤ) = 1 := by
              exact_mod_cast hj_eq
            rwa [Int.natAbs_of_nonneg hπ_nonneg] at hcast
          exact hπ_ne_one this
        have hp_le_nat : p ≤ (Zsqrtd.norm (Quotient.out π.1)).natAbs := by
          rw [hj_eq]; exact Nat.le_self_pow (by omega) p
        have hcast : (p : ℤ) ≤ ((Zsqrtd.norm (Quotient.out π.1)).natAbs : ℤ) := by
          exact_mod_cast hp_le_nat
        rwa [Int.natAbs_of_nonneg hπ_nonneg] at hcast
      have hmap_ge : ∀ m : Multiset { a : Associates GaussianInt // Irreducible a },
          (∀ π ∈ m, (p : ℤ) ≤ Zsqrtd.norm (Quotient.out π.1)) →
          (p : ℤ) ^ m.card ≤ (m.map fun π ↦ Zsqrtd.norm (Quotient.out π.1)).prod := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | @cons x xs ih =>
          rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
          have hx_pos : (0 : ℤ) ≤ Zsqrtd.norm (Quotient.out x.1) :=
            Zsqrtd.norm_nonneg (by decide) _
          have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ xs.card :=
            pow_nonneg (by exact_mod_cast hp.pos.le) _
          exact mul_le_mul (hm x (Multiset.mem_cons_self x xs))
            (ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)) hp_nonneg hx_pos
      exact hmap_ge s₀ hfactor
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    by_contra hgt
    have h3 : 3 ≤ s₀.card := Nat.lt_of_not_ge (by simpa [s₀] using hgt)
    have hp3 : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ s₀.card := pow_le_pow_right₀ (by linarith) h3
    have hsq_lt : (p : ℤ) ^ 2 < (p : ℤ) ^ 3 := by
      have : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
      nlinarith [sq_nonneg (p : ℤ)]
    have hchain : (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 2 := hp3.trans (hge_pow.trans hle_sq)
    linarith
  | coprime a b ha hb hcop iha ihb =>
    rw [card_divisors_coprime_mul hcop, mul_pow, Nat.cast_mul,
      gaussianInt_factors'_mul (by exact_mod_cast ha.ne_zero)
        (by exact_mod_cast hb.ne_zero)]
    exact (multiset_powerset_add_card_le _ _).trans
      (Nat.mul_le_mul (iha (le_of_lt ha)) (ihb (le_of_lt hb)))

/-- Bound
$\#\{(w_1, w_2) \in \mathbb{Z}^2 : w_1^2 + w_2^2 = M\} \le 4 \cdot (\#M.\mathrm{divisors})^2$
for every positive integer $M \ge 1$, proved via unique factorization in $\mathbb{Z}[i]$. -/
theorem card_sq_add_sq_eq_le {M : ℕ} (hM : 1 ≤ M) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun w ↦
      w.1 ^ 2 + w.2 ^ 2 = (M : ℤ)).card ≤ 4 * (M.divisors.card) ^ 2 := by
  classical
  let S := (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun w ↦
    w.1 ^ 2 + w.2 ^ 2 = (M : ℤ)
  let emb : ℤ × ℤ → GaussianInt := fun w ↦ ⟨w.1, w.2⟩
  have hemb_inj : Function.Injective emb := by
    intro w₁ w₂ h
    simp only [emb, Zsqrtd.ext_iff] at h
    exact Prod.ext h.1 h.2
  let F := (Associates.factors' (M : GaussianInt)).powerset.toFinset
  let P := F ×ˢ ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt)
  have hsub : S.image emb ⊆
      P.image fun q ↦ q.2 * (q.1.map fun π ↦ Quotient.out π.1).prod := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    have hw_eq : w.1 ^ 2 + w.2 ^ 2 = (M : ℤ) := (Finset.mem_filter.mp hw).2
    have hnorm : Zsqrtd.norm (emb w) = (M : ℤ) := by
      simpa [emb, Zsqrtd.norm_def, sq] using hw_eq
    have hdvd : emb w ∣ (M : GaussianInt) := by
      refine ⟨star (emb w), ?_⟩
      rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
      ext <;> simp
    have hM_ne : (M : GaussianInt) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hw_ne : emb w ≠ 0 := by
      rintro h0
      rw [h0, zero_dvd_iff] at hdvd
      exact hM_ne hdvd
    have hle := gaussianInt_factors'_mono hw_ne hM_ne hdvd
    obtain ⟨u, hu⟩ := gaussianInt_factors'_prod_mk (emb w) hw_ne
    refine Finset.mem_image.mpr ⟨(Associates.factors' (emb w), (u : GaussianInt)),
      Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle),
        gaussianInt_unit_mem u⟩, ?_⟩
    dsimp only
    rw [mul_comm, hu]
  have hcard1 : S.card = (S.image emb).card := (Finset.card_image_of_injective S hemb_inj).symm
  have hcard2 :
      (P.image fun q ↦ q.2 * (q.1.map fun π ↦ Quotient.out π.1).prod).card ≤ F.card * 4 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (by decide)
  rw [hcard1]
  refine ((Finset.card_le_card hsub).trans hcard2).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left 4 (gaussianInt_associates_factors_powerset_card_le hM)

end Papers.arxiv_2308_08411

end
