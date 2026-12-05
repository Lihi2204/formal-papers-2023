module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Shrinking Polynomials and Bounded Quasi-Progression Covers: Definitions (`arXiv:2302.00408`)

This module introduces the Section 3 definitions and structural API for Norbert Hegyvári,
*Covering shrinking polynomials by quasi progressions* (`arXiv:2302.00408`,
`main.tex`). All declarations live in `Papers.arxiv_2302_00408`.

## Main declarations

- **Shrinking polynomials and bounded quasi-progression covers (Section 3)**:
  - `IsEtaDensePrimeSet`, `IsEtaDensePrimeSet.pos`, `IsEtaDensePrimeSet.lt_one`,
    `IsEtaDensePrimeSet.infinite`, `isEtaDensePrimeSet_primes`
  - `modPrimeValueSet`, `mem_modPrimeValueSet`, `card_modPrimeValueSet_le`,
    `card_modPrimeValueSet_pos`
  - `IsEtaMuShrinkingPoly`, `IsShrinkingPoly`, `natValueSetUpTo`, `natValueSetUpTo_zero`,
    `natValueSetUpTo_X_pow_two`
  - `IsBoundedQuasiProgCover`, `quasiProgPolyCoverCost`, `quasiProgPolyCoverCost_eq_sInf_pos`,
    `quasiProgPolyCoverCost_le_sq_card`, `quasiProgPolyCoverCost_eq_one_of_empty`

## Source correspondence

- `main.tex` Section 3 (lines 225–247): `IsEtaDensePrimeSet`,
  `modPrimeValueSet`, `IsEtaMuShrinkingPoly`, `IsShrinkingPoly`, `natValueSetUpTo`,
  `IsBoundedQuasiProgCover`, `quasiProgPolyCoverCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408

open Polynomial

private lemma sInf_eq_of_cover_le' {A B : Set ℕ} (hAB : A ⊆ B)
    (hnorm : ∀ S ∈ B, ∃ S' ∈ A, S' ≤ S) : sInf A = sInf B := by
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have hB : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      obtain ⟨S', hS', _⟩ := hnorm S hS
      exact (Set.eq_empty_iff_forall_notMem.mp hA) S' hS'
    simp [hA, hB]
  · refine le_antisymm (le_csInf ?_ fun S hS ↦ ?_) (csInf_le_csInf (OrderBot.bddBelow B) hA hAB)
    · obtain ⟨S, hS⟩ := hA
      exact ⟨S, hAB hS⟩
    · obtain ⟨S', hS', hle⟩ := hnorm S hS
      exact (Nat.sInf_le hS').trans hle

/-! ### Section 3: Shrinking Polynomials and Bounded Quasi-Progression Covers -/


/-- A set of primes $P \subseteq \mathbb{N}$ is $\eta$-dense if $\eta > 0$ and
$|P \cap [1, x]| > \eta \pi(x)$ for all sufficiently large $x$. -/
def IsEtaDensePrimeSet (η : ℝ) (P : Set ℕ) : Prop :=
  0 < η ∧ (∀ p ∈ P, p.Prime) ∧
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      η * (Nat.primeCounting x : ℝ) <
        ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ)

theorem isEtaDensePrimeSet_def (η : ℝ) (P : Set ℕ) :
    IsEtaDensePrimeSet η P ↔
      0 < η ∧ (∀ p ∈ P, p.Prime) ∧
        ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
          η * (Nat.primeCounting x : ℝ) <
            ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ) :=
  Iff.rfl

/-- Positivity of the density parameter $\eta$ of an $\eta$-dense prime set. -/
theorem IsEtaDensePrimeSet.pos {η : ℝ} {P : Set ℕ} (h : IsEtaDensePrimeSet η P) : 0 < η :=
  h.1

/-- The density $\eta$ of any $\eta$-dense set of primes satisfies $\eta < 1$. -/
theorem IsEtaDensePrimeSet.lt_one {η : ℝ} {P : Set ℕ} (h : IsEtaDensePrimeSet η P) :
    η < 1 := by
  obtain ⟨_, hP, x₀, hx₀⟩ := h
  let x := max x₀ 2
  have hpi_pos : 0 < (Nat.primeCounting x : ℝ) := by
    have h2 : 2 ∈ Nat.primesLE x := Nat.mem_primesLE.mpr ⟨le_max_right _ _, Nat.prime_two⟩
    exact_mod_cast Nat.primesLE_card_eq_primeCounting x ▸ Finset.card_pos.mpr ⟨2, h2⟩
  have hcard_le :
      ((@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 x)).card : ℝ) ≤
        (Nat.primeCounting x : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hP p hp.2⟩
  have hlt := (hx₀ x (le_max_left _ _)).trans_le hcard_le
  nlinarith

/-- Any $\eta$-dense set of primes is infinite. -/
theorem IsEtaDensePrimeSet.infinite {η : ℝ} {P : Set ℕ} (h : IsEtaDensePrimeSet η P) :
    P.Infinite := by
  intro hfin
  obtain ⟨hη, _, x₀, hx₀⟩ := h
  let S := hfin.toFinset
  have hle : ∀ x : ℕ,
      (@Finset.filter ℕ (· ∈ P) (Classical.decPred _) (Finset.Icc 1 x)).card ≤ S.card :=
    fun x ↦ Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter] at hp
      exact hfin.mem_toFinset.mpr hp.2
  have hev : ∀ᶠ x in Filter.atTop, ((S.card : ℝ) + 1) / η ≤ (Nat.primeCounting x : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (((S.card : ℝ) + 1) / η)
    filter_upwards [Nat.tendsto_primeCounting.eventually_ge_atTop M] with x hx
    exact hM.le.trans (by exact_mod_cast hx)
  obtain ⟨x, hx0, hpi⟩ := (Filter.eventually_ge_atTop x₀ |>.and hev).exists
  have h1 : η * (Nat.primeCounting x : ℝ) < (S.card : ℝ) :=
    (hx₀ x hx0).trans_le (by exact_mod_cast hle x)
  have h2 : (S.card : ℝ) + 1 ≤ η * (Nat.primeCounting x : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpi hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at this
  linarith

/-- For any $0 < \eta < 1$, the set of all primes is $\eta$-dense. -/
theorem isEtaDensePrimeSet_primes {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    IsEtaDensePrimeSet η {p : ℕ | p.Prime} := by
  refine ⟨hη₀, fun _ hp ↦ hp, 2, fun x hx ↦ ?_⟩
  have hpi_pos : 0 < (Nat.primeCounting x : ℝ) := by
    have h2 : 2 ∈ Nat.primesLE x := Nat.mem_primesLE.mpr ⟨hx, Nat.prime_two⟩
    exact_mod_cast Nat.primesLE_card_eq_primeCounting x ▸ Finset.card_pos.mpr ⟨2, h2⟩
  have hfilt :
      @Finset.filter ℕ (· ∈ {p : ℕ | p.Prime}) (Classical.decPred _) (Finset.Icc 1 x) =
        Nat.primesLE x := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    ext p
    simp
  rw [hfilt, Nat.primesLE_card_eq_primeCounting]
  nlinarith



/-- The value set $f(\mathbb{F}_p) = \{f(x) \bmod p : x \in \mathbb{Z}/p\mathbb{Z}\}$ for $p > 0$,
and $\emptyset$ when $p = 0$. -/
noncomputable def modPrimeValueSet (f : ℤ[X]) (p : ℕ) : Finset (ZMod p) :=
  if hp : 0 < p then
    have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    Finset.univ.image fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x
  else ∅

theorem modPrimeValueSet_def (f : ℤ[X]) (p : ℕ) :
    modPrimeValueSet f p =
      if hp : 0 < p then
        have : NeZero p := ⟨Nat.ne_of_gt hp⟩
        Finset.univ.image fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x
      else ∅ :=
  rfl

@[simp, grind =]
theorem mem_modPrimeValueSet {f : ℤ[X]} {p : ℕ} {y : ZMod p} :
    y ∈ modPrimeValueSet f p ↔
      0 < p ∧ ∃ x : ZMod p, f.eval₂ (Int.castRingHom (ZMod p)) x = y := by
  rw [modPrimeValueSet_def]
  split_ifs with hp <;> simp [hp]

/-- For every modulus $p$, $|f(\mathbb{F}_p)| \le p$. -/
theorem card_modPrimeValueSet_le (f : ℤ[X]) (p : ℕ) : (modPrimeValueSet f p).card ≤ p := by
  rw [modPrimeValueSet_def]
  split_ifs with hp
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    calc
      (Finset.univ.image fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x).card
          ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
      _ = p := by rw [Finset.card_univ, ZMod.card]
  · simp

/-- For every positive modulus $p > 0$, $|f(\mathbb{F}_p)| > 0$. -/
theorem card_modPrimeValueSet_pos (f : ℤ[X]) {p : ℕ} (hp : 0 < p) :
    0 < (modPrimeValueSet f p).card :=
  Finset.card_pos.mpr
    ⟨f.eval₂ (Int.castRingHom (ZMod p)) 0, mem_modPrimeValueSet.mpr ⟨hp, 0, rfl⟩⟩

/-- $f \in \mathbb{Z}[X]$ is $(\eta, \mu)$-shrinking if there exists an $\eta$-dense prime set $P$
such that $|f(\mathbb{F}_p)| < \mu p$ for all sufficiently large $p \in P$. -/
def IsEtaMuShrinkingPoly (η μ : ℝ) (f : ℤ[X]) : Prop :=
  ∃ P : Set ℕ, IsEtaDensePrimeSet η P ∧
    ∃ p₀ : ℕ, ∀ p ∈ P, p₀ ≤ p → ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ)

theorem isEtaMuShrinkingPoly_def (η μ : ℝ) (f : ℤ[X]) :
    IsEtaMuShrinkingPoly η μ f ↔
      ∃ P : Set ℕ, IsEtaDensePrimeSet η P ∧
        ∃ p₀ : ℕ, ∀ p ∈ P, p₀ ≤ p → ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem isEtaMuShrinkingPoly_iff {η μ : ℝ} {f : ℤ[X]} :
    IsEtaMuShrinkingPoly η μ f ↔
      ∃ P : Set ℕ, IsEtaDensePrimeSet η P ∧
        ∃ p₀ : ℕ, ∀ p ∈ P, p₀ ≤ p → ((modPrimeValueSet f p).card : ℝ) < μ * (p : ℝ) :=
  Iff.rfl

/-- Monotonicity of `IsEtaMuShrinkingPoly` in the shrinking factor $\mu$. -/
theorem IsEtaMuShrinkingPoly.mono_mu {η μ₁ μ₂ : ℝ} {f : ℤ[X]}
    (h : IsEtaMuShrinkingPoly η μ₁ f) (hμ : μ₁ ≤ μ₂) : IsEtaMuShrinkingPoly η μ₂ f := by
  obtain ⟨P, hP, p₀, hp₀⟩ := h
  exact ⟨P, hP, p₀, fun p hp hge ↦
    (hp₀ p hp hge).trans_le (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg p))⟩

/-- Positivity of $\eta$ for an $(\eta, \mu)$-shrinking polynomial. -/
theorem IsEtaMuShrinkingPoly.pos_eta {η μ : ℝ} {f : ℤ[X]} (h : IsEtaMuShrinkingPoly η μ f) :
    0 < η :=
  h.choose_spec.1.pos

/-- Upper bound $\eta < 1$ for an $(\eta, \mu)$-shrinking polynomial. -/
theorem IsEtaMuShrinkingPoly.eta_lt_one {η μ : ℝ} {f : ℤ[X]} (h : IsEtaMuShrinkingPoly η μ f) :
    η < 1 :=
  h.choose_spec.1.lt_one

/-- Positivity of $\mu$ for an $(\eta, \mu)$-shrinking polynomial. -/
theorem IsEtaMuShrinkingPoly.pos_mu {η μ : ℝ} {f : ℤ[X]} (h : IsEtaMuShrinkingPoly η μ f) :
    0 < μ := by
  obtain ⟨P, hP, p₀, hp₀⟩ := h
  obtain ⟨p, hp, hge⟩ := hP.infinite.exists_gt p₀
  have hp_pos : 0 < p := (hP.2.1 p hp).pos
  have hcard : (0 : ℝ) < ((modPrimeValueSet f p).card : ℝ) := by
    exact_mod_cast card_modPrimeValueSet_pos f hp_pos
  exact pos_of_mul_pos_left (hcard.trans (hp₀ p hp hge.le)) (by exact_mod_cast hp_pos.le)

/-- $f \in \mathbb{Z}[X]$ is shrinking if it is $(\eta, \mu)$-shrinking for some
$0 < \eta, \mu \le 1$. -/
def IsShrinkingPoly (f : ℤ[X]) : Prop :=
  ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ IsEtaMuShrinkingPoly η μ f

theorem isShrinkingPoly_def (f : ℤ[X]) :
    IsShrinkingPoly f ↔
      ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ IsEtaMuShrinkingPoly η μ f :=
  Iff.rfl

@[simp, grind =]
theorem isShrinkingPoly_iff {f : ℤ[X]} :
    IsShrinkingPoly f ↔
      ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ IsEtaMuShrinkingPoly η μ f :=
  Iff.rfl

/-- An $(\eta, \mu)$-shrinking polynomial with $\mu \le 1$ is shrinking. -/
theorem IsEtaMuShrinkingPoly.isShrinkingPoly {η μ : ℝ} {f : ℤ[X]}
    (h : IsEtaMuShrinkingPoly η μ f) (hμ : μ ≤ 1) : IsShrinkingPoly f :=
  ⟨η, μ, h.pos_eta, h.eta_lt_one.le, h.pos_mu, hμ, h⟩

/-- The finite set $f_N = f(\mathbb{N}) \cap \{1, 2, \dots, N\}$ of positive natural values
attained by $f$ on $\mathbb{N}$ up to $N$. -/
noncomputable def natValueSetUpTo (f : ℤ[X]) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun n ↦ ∃ x : ℕ, f.eval (x : ℤ) = (n : ℤ))
    (Classical.decPred _) (Finset.Icc 1 N)

theorem natValueSetUpTo_def (f : ℤ[X]) (N : ℕ) :
    natValueSetUpTo f N =
      @Finset.filter ℕ (fun n ↦ ∃ x : ℕ, f.eval (x : ℤ) = (n : ℤ))
        (Classical.decPred _) (Finset.Icc 1 N) :=
  rfl

@[simp, grind =]
theorem mem_natValueSetUpTo {f : ℤ[X]} {N n : ℕ} :
    n ∈ natValueSetUpTo f N ↔ 1 ≤ n ∧ n ≤ N ∧ ∃ x : ℕ, f.eval (x : ℤ) = (n : ℤ) := by
  rw [natValueSetUpTo_def]
  simp [and_assoc]

/-- Every element of $f_N$ belongs to $\{1, \dots, N\}$. -/
theorem natValueSetUpTo_subset_Icc (f : ℤ[X]) (N : ℕ) :
    natValueSetUpTo f N ⊆ Finset.Icc 1 N := by
  intro n hn
  obtain ⟨h1, hN, _⟩ := mem_natValueSetUpTo.mp hn
  exact Finset.mem_Icc.mpr ⟨h1, hN⟩

@[simp]
theorem natValueSetUpTo_zero (N : ℕ) : natValueSetUpTo (0 : ℤ[X]) N = ∅ := by
  ext n
  simp only [mem_natValueSetUpTo, Polynomial.eval_zero, Finset.notMem_empty, iff_false, not_and,
    not_exists]
  intro h1 _ _ h0
  omega

@[simp]
theorem natValueSetUpTo_X_pow_two (N : ℕ) :
    natValueSetUpTo (Polynomial.X ^ 2 : ℤ[X]) N = squaresUpTo N := by
  ext n
  simp only [mem_natValueSetUpTo, Polynomial.eval_pow, Polynomial.eval_X, mem_squaresUpTo]
  constructor
  · rintro ⟨hn1, hnN, x, hx⟩
    have hxsq : x ^ 2 = n := by exact_mod_cast hx
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · omega
      · exact hx_pos
    exact ⟨x, hx1, Nat.le_sqrt'.mpr (hxsq.symm ▸ hnN), hxsq⟩
  · rintro ⟨x, hx1, hx_le, rfl⟩
    exact ⟨Nat.one_le_pow 2 x hx1, Nat.le_sqrt'.mp hx_le, x, by norm_cast⟩



/-- A system of $T \ge 1$ sets $X_1, \dots, X_T \subseteq \{1, \dots, N\}$ covering $f_N$, where
each $X_i$ is `CP-{D_i, (D_i + 1)_{\log^A N}}`. -/
def IsBoundedQuasiProgCover (A : ℝ) (f : Polynomial ℤ) (N T : ℕ) (D : Fin T → ℕ)
    (X : Fin T → Finset ℕ) : Prop :=
  1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧
    (∀ i, IsBoundedStepPairQuasiProg (D i) (Real.log N ^ A) (X i)) ∧
    ∀ q ∈ natValueSetUpTo f N, ∃ i : Fin T, q ∈ X i

theorem isBoundedQuasiProgCover_def (A : ℝ) (f : Polynomial ℤ) (N T : ℕ) (D : Fin T → ℕ)
    (X : Fin T → Finset ℕ) :
    IsBoundedQuasiProgCover A f N T D X ↔
      1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧
        (∀ i, IsBoundedStepPairQuasiProg (D i) (Real.log N ^ A) (X i)) ∧
        ∀ q ∈ natValueSetUpTo f N, ∃ i : Fin T, q ∈ X i :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedQuasiProgCover_iff {A : ℝ} {f : Polynomial ℤ} {N T : ℕ} {D : Fin T → ℕ}
    {X : Fin T → Finset ℕ} :
    IsBoundedQuasiProgCover A f N T D X ↔
      1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧
        (∀ i, IsBoundedStepPairQuasiProg (D i) (Real.log N ^ A) (X i)) ∧
        ∀ q ∈ natValueSetUpTo f N, ∃ i : Fin T, q ∈ X i :=
  Iff.rfl

/-- For $N \ge 1$, the single interval $\{1, \dots, N\}$ covers $f_N$ with zero $(D_i + 1)$ gaps. -/
theorem isBoundedQuasiProgCover_interval (A : ℝ) (f : Polynomial ℤ) {N : ℕ} (hN : 1 ≤ N) :
    IsBoundedQuasiProgCover A f N 1 (fun _ ↦ 1) (fun _ ↦ Finset.Icc 1 N) := by
  have hpow : 0 ≤ Real.log (N : ℝ) ^ A :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) A
  exact ⟨le_rfl, fun _ ↦ Finset.Subset.rfl, fun _ ↦ isBoundedStepPairQuasiProg_Icc hN hpow,
    fun _ hq ↦ ⟨0, natValueSetUpTo_subset_Icc f N hq⟩⟩

/-- Any bounded quasi-progression cover admits positive step parameters $D'_i \ge 1$ for the
same sets $X_i$. -/
theorem IsBoundedQuasiProgCover.exists_pos_steps {A : ℝ} {f : Polynomial ℤ} {N T : ℕ}
    {D : Fin T → ℕ} {X : Fin T → Finset ℕ} (h : IsBoundedQuasiProgCover A f N T D X) :
    ∃ D' : Fin T → ℕ, (∀ i, 1 ≤ D' i) ∧ IsBoundedQuasiProgCover A f N T D' X := by
  have hstep : ∀ i, ∃ d, 1 ≤ d ∧ IsBoundedStepPairQuasiProg d (Real.log N ^ A) (X i) := fun i ↦
    exists_isBoundedStepPairQuasiProg_iff_pos.mp ⟨D i, h.2.2.1 i⟩
  choose D' hD1 hDX using hstep
  exact ⟨D', hD1, h.1, h.2.1, hDX, h.2.2.2⟩



/-- The polynomial quasi-progression covering cost
$H_{A, d}(f_N) = \min_{\bigcup X_i \supseteq f_N} T \sum_{i=1}^T |X_i|$. -/
noncomputable def quasiProgPolyCoverCost (A : ℝ) (f : ℤ[X]) (N : ℕ) : ℕ :=
  sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    IsBoundedQuasiProgCover A f N T D X ∧ S = T * ∑ i : Fin T, (X i).card}

theorem quasiProgPolyCoverCost_def (A : ℝ) (f : ℤ[X]) (N : ℕ) :
    quasiProgPolyCoverCost A f N =
      sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsBoundedQuasiProgCover A f N T D X ∧ S = T * ∑ i : Fin T, (X i).card} :=
  rfl

/-- For $N \ge 1$, the minimum `quasiProgPolyCoverCost A f N` is attained by some
bounded quasi-progression cover. -/
theorem exists_isBoundedQuasiProgCover_eq_cost (A : ℝ) (f : ℤ[X]) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
      IsBoundedQuasiProgCover A f N T D X ∧
        quasiProgPolyCoverCost A f N = T * ∑ i : Fin T, (X i).card := by
  have hne : {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
      IsBoundedQuasiProgCover A f N T D X ∧ S = T * ∑ i : Fin T, (X i).card}.Nonempty :=
    ⟨N, 1, _, _, isBoundedQuasiProgCover_interval A f hN, by simp⟩
  exact Nat.sInf_mem hne

/-- Any bounded quasi-progression cover of $f_N$ gives an upper bound on
`quasiProgPolyCoverCost A f N`. -/
theorem quasiProgPolyCoverCost_le_of_cover {A : ℝ} {f : ℤ[X]} {N T : ℕ} {D : Fin T → ℕ}
    {X : Fin T → Finset ℕ} (h : IsBoundedQuasiProgCover A f N T D X) :
    quasiProgPolyCoverCost A f N ≤ T * ∑ i : Fin T, (X i).card :=
  Nat.sInf_le ⟨T, D, X, h, rfl⟩

/-- Lower-bound characterization of `quasiProgPolyCoverCost A f N` for $N \ge 1$. -/
theorem le_quasiProgPolyCoverCost_iff {A : ℝ} {f : ℤ[X]} {N B : ℕ} (hN : 1 ≤ N) :
    B ≤ quasiProgPolyCoverCost A f N ↔
      ∀ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsBoundedQuasiProgCover A f N T D X → B ≤ T * ∑ i : Fin T, (X i).card := by
  refine ⟨fun hB T D X hcov ↦ hB.trans (quasiProgPolyCoverCost_le_of_cover hcov), fun h ↦ ?_⟩
  obtain ⟨T, D, X, hcov, hcost⟩ := exists_isBoundedQuasiProgCover_eq_cost A f hN
  exact hcost ▸ h T D X hcov

/-- The interval cover gives $H_{A, d}(f_N) \le N$ for all $N$. -/
theorem quasiProgPolyCoverCost_le_self (A : ℝ) (f : ℤ[X]) (N : ℕ) :
    quasiProgPolyCoverCost A f N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [quasiProgPolyCoverCost_def]
    have hempty : {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsBoundedQuasiProgCover A f 0 T D X ∧ S = T * ∑ i : Fin T, (X i).card} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro S ⟨T, D, X, ⟨hT, hsub, hqp, _⟩, rfl⟩
      obtain ⟨x, hx⟩ := (hqp ⟨0, hT⟩).1.1
      have hmem := Finset.mem_Icc.mp (hsub ⟨0, hT⟩ hx)
      omega
    rw [hempty, Nat.sInf_empty]
  · simpa using quasiProgPolyCoverCost_le_of_cover (isBoundedQuasiProgCover_interval A f hN)

/-- Restricting step parameters in `IsBoundedQuasiProgCover` to $D_i \ge 1$ leaves the infimum
cost `quasiProgPolyCoverCost A f N` unchanged. -/
theorem quasiProgPolyCoverCost_eq_sInf_pos (A : ℝ) (f : ℤ[X]) (N : ℕ) :
    quasiProgPolyCoverCost A f N =
      sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        (∀ i, 1 ≤ D i) ∧ IsBoundedQuasiProgCover A f N T D X ∧
          S = T * ∑ i : Fin T, (X i).card} := by
  rw [quasiProgPolyCoverCost_def]
  let S₁ : Set ℕ := {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    (∀ i, 1 ≤ D i) ∧ IsBoundedQuasiProgCover A f N T D X ∧
      S = T * ∑ i : Fin T, (X i).card}
  let S₂ : Set ℕ := {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    IsBoundedQuasiProgCover A f N T D X ∧ S = T * ∑ i : Fin T, (X i).card}
  change sInf S₂ = sInf S₁
  refine (sInf_eq_of_cover_le' (A := S₁) (B := S₂) ?_ ?_).symm
  · rintro S ⟨T, D, X, _, hcov, hS⟩; exact ⟨T, D, X, hcov, hS⟩
  · rintro S ⟨T, D, X, hcov, hS⟩
    obtain ⟨D', hD', hcov'⟩ := hcov.exists_pos_steps
    exact ⟨T * ∑ i : Fin T, (X i).card, ⟨T, D', X, hD', hcov', rfl⟩, hS.ge⟩

/-- Covering a nonempty value set $f_N$ by singletons shows
$H_{A, d}(f_N) \le |f_N|^2$. -/
theorem quasiProgPolyCoverCost_le_sq_card (A : ℝ) (f : ℤ[X]) {N : ℕ}
    (hf : (natValueSetUpTo f N).Nonempty) :
    quasiProgPolyCoverCost A f N ≤ (natValueSetUpTo f N).card ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := hf
  have hq₀_icc := Finset.mem_Icc.mp (natValueSetUpTo_subset_Icc f N hq₀)
  have hpow : 0 ≤ Real.log (N : ℝ) ^ A :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hq₀_icc.1.trans hq₀_icc.2)) A
  let T := (natValueSetUpTo f N).card
  have hT : 1 ≤ T := Finset.card_pos.mpr ⟨q₀, hq₀⟩
  let e := (natValueSetUpTo f N).orderEmbOfFin (rfl : (natValueSetUpTo f N).card = T)
  let X : Fin T → Finset ℕ := fun i ↦ {e i}
  have hcov : IsBoundedQuasiProgCover A f N T (fun _ ↦ 1) X := by
    refine ⟨hT, fun i ↦ Finset.singleton_subset_iff.mpr
        (natValueSetUpTo_subset_Icc f N (Finset.orderEmbOfFin_mem _ _ i)),
      fun i ↦ isBoundedStepPairQuasiProg_singleton 1 (e i) hpow, fun q hq ↦ ?_⟩
    have hq_range : q ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hq
    obtain ⟨i, rfl⟩ := hq_range
    exact ⟨i, Finset.mem_singleton_self _⟩
  simpa [X, T, sq] using quasiProgPolyCoverCost_le_of_cover hcov

/-- When $N \ge 1$ and $f_N = \emptyset$, the minimum quasi-progression cover cost is $1$. -/
theorem quasiProgPolyCoverCost_eq_one_of_empty (A : ℝ) (f : ℤ[X]) {N : ℕ} (hN : 1 ≤ N)
    (hf : natValueSetUpTo f N = ∅) : quasiProgPolyCoverCost A f N = 1 := by
  have hpow : 0 ≤ Real.log (N : ℝ) ^ A :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) A
  have hupper : quasiProgPolyCoverCost A f N ≤ 1 := by
    have hcov : IsBoundedQuasiProgCover A f N 1 (fun _ ↦ 1) (fun _ ↦ {1}) :=
      ⟨le_rfl, fun _ ↦ Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩),
        fun _ ↦ isBoundedStepPairQuasiProg_singleton 1 1 hpow,
        fun _ hq ↦ by simp [hf] at hq⟩
    simpa using quasiProgPolyCoverCost_le_of_cover hcov
  have hlower : 1 ≤ quasiProgPolyCoverCost A f N := by
    obtain ⟨T, D, X, hcov, hcost⟩ := exists_isBoundedQuasiProgCover_eq_cost A f hN
    rw [hcost]
    have hT : 1 ≤ T := hcov.1
    have hcard0 : 1 ≤ (X ⟨0, hT⟩).card := Finset.card_pos.mpr (hcov.2.2.1 ⟨0, hT⟩).1.1
    have hsum : 1 ≤ ∑ i : Fin T, (X i).card :=
      hcard0.trans (Finset.single_le_sum (f := fun i ↦ (X i).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
    exact Nat.mul_pos hT hsum
  exact le_antisymm hupper hlower

end Papers.arxiv_2302_00408
