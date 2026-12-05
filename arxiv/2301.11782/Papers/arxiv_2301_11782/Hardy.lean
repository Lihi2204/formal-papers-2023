module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Beurling.Zeta

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Beurling Hardy Space $\mathcal{H}_P^2$, Multiplicative Convolution, and Helson's Conjecture

This module provides the Beurling Hardy-space definitions and multiplicative convolution toolkit
used in `HardyCounterexample.lean` and `MainTheorem.lean` (Sections 1 and 3 of Broucke,
Kouroupis, and Perfekt, *A note on Bohr's theorem for Beurling integer systems*,
`arXiv:2301.11782`):

- `finite_mulFiber`, `mulConv`, `mulConv_eq_sum`: multiplicative convolution on $\mathbb{N}_P$.
- `deltaOne`, `deltaOne_one`, `deltaOne_of_ne_one`: unit element $\delta_1$ on $\mathbb{N}_P$.
- `MemHardyH2`, `memHardyH2_iff_summable_sq`, `seqCoeff`, `seqCoeff_def`: membership in the
  Beurling Hilbert--Hardy space $\mathcal{H}_P^2$ and ordered coefficient sequences.
- `IsOuter`, `isOuter_of_mulConv_eq_deltaOne`: outer elements of $\mathcal{H}_P^2$ and the
  signed multiplicative Cauchy--Schwarz criterion
  $a, a \star a, b, |b| \star |b| \in \mathcal{H}_P^2$ with $a \star b = \delta_1 \implies a$ outer.
- `IsUnitChar`, `HelsonPropertyFor`, `HelsonConjecture`: character twists and Helson's
  conjecture for Bohr-spaced Beurling prime systems.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset Set
open scoped Topology

/-! ### 1. Multiplicative Fibers, Convolution, Unit, and $\mathcal{H}_P^2$ -/

/-- For a Beurling prime set $P$ and $\nu \in \mathbb{N}_P$, the set of factorization pairs
$\{(u, v) \in \mathbb{N}_P \times \mathbb{N}_P : u v = \nu\}$ is finite. -/
theorem finite_mulFiber {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) :
    {uv : integers P × integers P | uv.1 * uv.2 = ν}.Finite := by
  have hfin : {μ : integers P | (μ : ℝ) ≤ (ν : ℝ)}.Finite :=
    ((finite_integers_inter_Iic hP (ν : ℝ)).preimage Subtype.val_injective.injOn).subset
      fun μ hμ ↦ ⟨μ.2, hμ⟩
  refine (hfin.prod hfin).subset fun uv huv ↦ ?_
  have hmul : (uv.1 : ℝ) * (uv.2 : ℝ) = (ν : ℝ) := congrArg Subtype.val huv
  refine ⟨?_, ?_⟩
  · exact (le_mul_of_one_le_right (hP.pos_of_mem_integers uv.1.2).le
      (hP.one_le_of_mem_integers uv.2.2)).trans_eq hmul
  · exact (le_mul_of_one_le_left (hP.pos_of_mem_integers uv.2.2).le
      (hP.one_le_of_mem_integers uv.1.2)).trans_eq hmul

open Classical in
/-- Multiplicative Dirichlet convolution $(f \star g)(\nu) = \sum_{u v = \nu} f(u) g(v)$ on
$\mathbb{N}_P$. -/
noncomputable def mulConv (P : Set ℝ) (f g : integers P → ℂ) (ν : integers P) : ℂ :=
  if hP : IsPrimeSet P then
    ∑ uv ∈ (finite_mulFiber hP ν).toFinset, f uv.1 * g uv.2
  else 0

/-- Sum expansion of `mulConv P f g ν` when `IsPrimeSet P`. -/
theorem mulConv_eq_sum {P : Set ℝ} (hP : IsPrimeSet P) (f g : integers P → ℂ)
    (ν : integers P) :
    mulConv P f g ν = ∑ uv ∈ (finite_mulFiber hP ν).toFinset, f uv.1 * g uv.2 := by
  simp [mulConv, hP]

open Classical in
/-- Multiplicative convolution identity $\delta_1$ on $\mathbb{N}_P$. -/
noncomputable def deltaOne (P : Set ℝ) (ν : integers P) : ℂ :=
  if ν = 1 then 1 else 0

@[simp]
theorem deltaOne_one {P : Set ℝ} : deltaOne P 1 = 1 := by
  simp [deltaOne]

/-- Outside $1 \in \mathbb{N}_P$, `deltaOne P` vanishes. -/
theorem deltaOne_of_ne_one {P : Set ℝ} {ν : integers P} (h : ν ≠ 1) : deltaOne P ν = 0 := by
  simp [deltaOne, h]

/-- Membership in the Beurling Hilbert--Hardy space $\mathcal{H}_P^2$: square-summability of the
coefficient sequence on $\mathbb{N}_P$. -/
def MemHardyH2 (P : Set ℝ) (a : integers P → ℂ) : Prop :=
  Summable (fun ν : integers P ↦ ‖a ν‖ ^ 2)

/-- Characterization of `MemHardyH2 P a` by square-summability. -/
theorem memHardyH2_iff_summable_sq {P : Set ℝ} {a : integers P → ℂ} :
    MemHardyH2 P a ↔ Summable (fun ν : integers P ↦ ‖a ν‖ ^ 2) := Iff.rfl

/-- Sequence of coefficients ordered along the canonical enumeration `integerOrderIsoNat`. -/
noncomputable def seqCoeff {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : integers P → ℂ) (n : ℕ) : ℂ :=
  a (integerOrderIsoNat hP hne n)

/-- Definitional unfolding of `seqCoeff`. -/
theorem seqCoeff_def {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : integers P → ℂ) (n : ℕ) :
    seqCoeff hP hne a n = a (integerOrderIsoNat hP hne n) := by
  unfold seqCoeff; rfl

/-! ### 2. Outer Elements and Signed Multiplicative Cauchy--Schwarz -/

/-- An element $a \in \mathcal{H}_P^2$ is outer if the unit $\delta_1$ lies in the
$\mathcal{H}_P^2$-closure of the Beurling Dirichlet-polynomial multiples
$\{a \star p : p \in \mathbb{N}_P \to_0 \mathbb{C}\}$. -/
def IsOuter {P : Set ℝ} (_hP : IsPrimeSet P) (a : integers P → ℂ) : Prop :=
  MemHardyH2 P a ∧
    ∀ ε : ℝ, 0 < ε → ∃ p : integers P →₀ ℂ,
      Summable (fun ν : integers P ↦ ‖mulConv P a p ν - deltaOne P ν‖ ^ 2) ∧
      (∑' ν : integers P, ‖mulConv P a p ν - deltaOne P ν‖ ^ 2) < ε ^ 2

section MultiplicativeCauchySchwarz

private noncomputable def expEquiv {P : Set ℝ} (hP : IsPrimeSet P) :
    integers P ≃ (P →₀ ℕ) :=
  (factorizationMulEquiv hP).symm.toEquiv.trans Multiplicative.toAdd

private lemma expEquiv_mul {P : Set ℝ} (hP : IsPrimeSet P) (u v : integers P) :
    expEquiv hP (u * v) = expEquiv hP u + expEquiv hP v := by
  change Multiplicative.toAdd ((factorizationMulEquiv hP).symm (u * v)) =
    Multiplicative.toAdd ((factorizationMulEquiv hP).symm u) +
      Multiplicative.toAdd ((factorizationMulEquiv hP).symm v)
  rw [map_mul, toAdd_mul]

private noncomputable def buildInt {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P)
    (f : E → ℕ) : integers P :=
  (expEquiv hP).symm (∑ p : E, Finsupp.single p.1 (f p))

private lemma expEquiv_buildInt_apply {P : Set ℝ} [DecidableEq P] (hP : IsPrimeSet P)
    (E : Finset P) (f : E → ℕ) (q : P) :
    expEquiv hP (buildInt hP E f) q = if hq : q ∈ E then f ⟨q, hq⟩ else 0 := by
  rw [buildInt, Equiv.apply_symm_apply]
  have hsum : ∀ u : Finset E, (∑ p ∈ u, Finsupp.single p.1 (f p)) q =
      ∑ p ∈ u, Finsupp.single p.1 (f p) q := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum Finset.univ]
  by_cases hq : q ∈ E
  · rw [dite_eq_left hq, Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · rintro ⟨r, _⟩ _ hne
      exact Finsupp.single_eq_of_ne fun h ↦ hne (Subtype.ext h.symm)
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hq]
    exact Finset.sum_eq_zero fun r _ ↦ Finsupp.single_eq_of_ne fun h ↦ hq (h ▸ r.2)

private lemma buildInt_injective {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) :
    Function.Injective (buildInt hP E) := by
  classical
  intro f₁ f₂ heq
  funext ⟨q, hq⟩
  have h := congrArg (fun ν ↦ expEquiv hP ν q) heq
  simpa [expEquiv_buildInt_apply, hq] using h

private noncomputable def charAt {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (M : ℕ)
    (ν : integers P) (x : E → Fin M) : ℂ :=
  ∏ p : E, Complex.exp (2 * Real.pi * I *
    (((expEquiv hP ν p.1 : ℕ) : ℂ) * ((x p : ℕ) : ℂ)) / (M : ℂ))

private lemma charAt_mul {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (M : ℕ)
    (u v : integers P) (x : E → Fin M) :
    charAt hP E M (u * v) x = charAt hP E M u x * charAt hP E M v x := by
  simp only [charAt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Complex.exp_add, expEquiv_mul, Finsupp.add_apply]
  congr 1; push_cast; ring

private lemma sum_charAt_mul_conj {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) {M : ℕ}
    (hM : 0 < M) {u v : integers P}
    (hu_supp : (expEquiv hP u).support ⊆ E) (hv_supp : (expEquiv hP v).support ⊆ E)
    (hu_lt : ∀ p ∈ E, expEquiv hP u p < M) (hv_lt : ∀ p ∈ E, expEquiv hP v p < M) :
    (∑ x : E → Fin M, charAt hP E M u x * starRingEnd ℂ (charAt hP E M v x)) =
      if u = v then ((M ^ E.card : ℕ) : ℂ) else 0 := by
  let ζ : E → ℂ := fun p ↦ Complex.exp (2 * Real.pi * I *
    (((expEquiv hP u p.1 : ℤ) - (expEquiv hP v p.1 : ℤ) : ℤ) : ℂ) / (M : ℂ))
  have hterm : ∀ x : E → Fin M,
      charAt hP E M u x * starRingEnd ℂ (charAt hP E M v x) =
        ∏ p : E, (ζ p) ^ (x p : ℕ) := fun x ↦ by
    simp only [charAt, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, Int.cast_sub, Int.cast_natCast]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (p : E) (k : Fin M) ↦ (ζ p) ^ (k : ℕ))]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl]
    have h1 : ∀ p : E, ζ p = 1 := fun p ↦ by simp [ζ]
    simp_rw [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.cast_pow]
  · rw [ite_eq_right huv]
    have hne : expEquiv hP u ≠ expEquiv hP v := fun h ↦ huv ((expEquiv hP).injective h)
    have hex : ∃ p : E, expEquiv hP u p.1 ≠ expEquiv hP v p.1 := by
      by_contra hall
      push Not at hall
      refine hne (Finsupp.ext fun q ↦ ?_)
      by_cases hq : q ∈ E
      · exact hall ⟨q, hq⟩
      · have h1 : expEquiv hP u q = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hq (hu_supp h)
        have h2 : expEquiv hP v q = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hq (hv_supp h)
        rw [h1, h2]
    obtain ⟨p₀, hp₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (ζ p₀) ^ k) M]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpow : (ζ p₀) ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * I *
          (((expEquiv hP u p₀.1 : ℤ) - (expEquiv hP v p₀.1 : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
          (((expEquiv hP u p₀.1 : ℤ) - (expEquiv hP v p₀.1 : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * I) := by
        field_simp [hM_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hζ_ne : ζ p₀ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hdiv : (((expEquiv hP u p₀.1 : ℤ) - (expEquiv hP v p₀.1 : ℤ) : ℤ) : ℂ) =
          ((k * (M : ℤ) : ℤ) : ℂ) := by
        have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : (2 * Real.pi * I) *
            ((((expEquiv hP u p₀.1 : ℤ) - (expEquiv hP v p₀.1 : ℤ) : ℤ) : ℂ) /
              (M : ℂ)) =
            (2 * Real.pi * I) * (k : ℂ) := by
          linear_combination hk
        have hq := mul_left_cancel₀ h2piI hk'
        have := (div_eq_iff hM_ne).mp hq
        simpa using this
      have hint : (expEquiv hP u p₀.1 : ℤ) - (expEquiv hP v p₀.1 : ℤ) = k * (M : ℤ) :=
        Int.cast_injective hdiv
      have huM := hu_lt p₀.1 p₀.2
      have hvM := hv_lt p₀.1 p₀.2
      have hk0 : k = 0 := by nlinarith
      subst hk0
      exact hp₀ (by omega)
    have hgeom := geom_sum_mul (ζ p₀) M
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma discrete_parseval {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) {M : ℕ}
    (hM : 0 < M) (T : Finset (integers P)) (c : integers P → ℂ)
    (hT : ∀ ν ∈ T, (expEquiv hP ν).support ⊆ E ∧ ∀ p ∈ E, expEquiv hP ν p < M) :
    (∑ x : E → Fin M, ‖∑ ν ∈ T, c ν * charAt hP E M ν x‖ ^ 2) =
      ((M ^ E.card : ℕ) : ℝ) * ∑ ν ∈ T, ‖c ν‖ ^ 2 := by
  have hc : ((∑ x : E → Fin M, ‖∑ ν ∈ T, c ν * charAt hP E M ν x‖ ^ 2 : ℝ) : ℂ) =
      ((((M ^ E.card : ℕ) : ℝ) * ∑ ν ∈ T, ‖c ν‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hsq]
    trans ∑ x : E → Fin M, ∑ u ∈ T, ∑ v ∈ T,
        (c u * starRingEnd ℂ (c v)) *
          (charAt hP E M u x * starRingEnd ℂ (charAt hP E M v x))
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_mul]; ring
    rw [Finset.sum_comm]
    have hswap : ∀ u ∈ T,
        (∑ x : E → Fin M, ∑ v ∈ T,
          (c u * starRingEnd ℂ (c v)) *
            (charAt hP E M u x * starRingEnd ℂ (charAt hP E M v x))) =
        (c u * starRingEnd ℂ (c u)) * ((M ^ E.card : ℕ) : ℂ) := fun u hu ↦ by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ T,
          (∑ x : E → Fin M, (c u * starRingEnd ℂ (c v)) *
            (charAt hP E M u x * starRingEnd ℂ (charAt hP E M v x))) =
          if u = v then (c u * starRingEnd ℂ (c u)) * ((M ^ E.card : ℕ) : ℂ)
          else 0 := fun v hv ↦ by
        rw [← Finset.mul_sum,
          sum_charAt_mul_conj hP E hM (hT u hu).1 (hT v hv).1 (hT u hu).2 (hT v hv).2]
        split_ifs with h
        · subst h; rfl
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq T u, ite_eq_left hu]
    rw [Finset.sum_congr rfl hswap, ← Finset.sum_mul, mul_comm, Nat.cast_pow]
  exact Complex.ofReal_injective hc

private lemma mulConv_finite_support_cs {P : Set ℝ} (hP : IsPrimeSet P)
    (S : Finset (integers P)) (f g : integers P → ℂ)
    (hf : ∀ ν ∉ S, f ν = 0) (hg : ∀ ν ∉ S, g ν = 0) :
    let T := S.image₂ (· * ·) S
    (∑ ν ∈ T, ‖mulConv P f g ν‖ ^ 2) ^ 2 ≤
      (∑ ν ∈ T, ‖mulConv P f f ν‖ ^ 2) * (∑ ν ∈ T, ‖mulConv P g g ν‖ ^ 2) := by
  classical
  intro T
  let E : Finset P := S.biUnion fun ν ↦ (expEquiv hP ν).support
  let K : ℕ := 1 + S.sup fun ν ↦ E.sup fun p ↦ expEquiv hP ν p
  let M : ℕ := 2 * K + 1
  have hM_pos : 0 < M := by positivity
  have hT_bound : ∀ ν ∈ T,
      (expEquiv hP ν).support ⊆ E ∧ ∀ p ∈ E, expEquiv hP ν p < M := by
    intro ν hν
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.mp hν
    have hu_supp : (expEquiv hP u).support ⊆ E :=
      Finset.subset_biUnion_of_mem (fun ν ↦ (expEquiv hP ν).support) hu
    have hv_supp : (expEquiv hP v).support ⊆ E :=
      Finset.subset_biUnion_of_mem (fun ν ↦ (expEquiv hP ν).support) hv
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [expEquiv_mul] at hp
      exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim (fun h ↦ hu_supp h)
        (fun h ↦ hv_supp h)
    · intro p hp
      rw [expEquiv_mul, Finsupp.add_apply]
      have hu_le : expEquiv hP u p ≤ S.sup fun w ↦ E.sup fun q ↦ expEquiv hP w q :=
        (Finset.le_sup (f := fun q ↦ expEquiv hP u q) hp).trans
          (Finset.le_sup (f := fun w ↦ E.sup fun q ↦ expEquiv hP w q) hu)
      have hv_le : expEquiv hP v p ≤ S.sup fun w ↦ E.sup fun q ↦ expEquiv hP w q :=
        (Finset.le_sup (f := fun q ↦ expEquiv hP v q) hp).trans
          (Finset.le_sup (f := fun w ↦ E.sup fun q ↦ expEquiv hP w q) hv)
      omega
  have hprod_eq : ∀ (a b : integers P → ℂ),
      (∀ ν ∉ S, a ν = 0) → (∀ ν ∉ S, b ν = 0) →
      ∀ x : E → Fin M,
        (∑ u ∈ S, a u * charAt hP E M u x) * (∑ v ∈ S, b v * charAt hP E M v x) =
          ∑ ν ∈ T, mulConv P a b ν * charAt hP E M ν x := by
    intro a b ha hb x
    rw [Finset.sum_mul_sum]
    have hmul_sum : ∀ ν ∈ T, mulConv P a b ν * charAt hP E M ν x =
        ∑ uv ∈ (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 = ν),
          (a uv.1 * charAt hP E M uv.1 x) * (b uv.2 * charAt hP E M uv.2 x) := fun ν _ ↦ by
      rw [mulConv_eq_sum hP, Finset.sum_mul]
      have hsub_zero : ∀ uv ∈ (finite_mulFiber hP ν).toFinset,
          uv ∉ (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 = ν) →
          a uv.1 * b uv.2 * charAt hP E M ν x = 0 := fun uv huv hnot ↦ by
        have hmul : uv.1 * uv.2 = ν := (finite_mulFiber hP ν).mem_toFinset.mp huv
        have hnotS : ¬ (uv.1 ∈ S ∧ uv.2 ∈ S) := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h, hmul⟩)
        by_cases h1 : uv.1 ∈ S
        · have h2 : uv.2 ∉ S := fun h2 ↦ hnotS ⟨h1, h2⟩
          simp [hb uv.2 h2]
        · simp [ha uv.1 h1]
      have hsub : (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 = ν) ⊆
          (finite_mulFiber hP ν).toFinset :=
        fun uv huv ↦ (finite_mulFiber hP ν).mem_toFinset.mpr (Finset.mem_filter.mp huv).2
      rw [← Finset.sum_subset hsub hsub_zero]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hmul : uv.1 * uv.2 = ν := (Finset.mem_filter.mp huv).2
      rw [← hmul, charAt_mul]; ring
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S ×ˢ S) (t := T)
      (g := fun uv : integers P × integers P ↦ uv.1 * uv.2)
      (f := fun uv ↦ (a uv.1 * charAt hP E M uv.1 x) * (b uv.2 * charAt hP E M uv.2 x))
      (fun uv huv ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp huv
        exact Finset.mem_image₂.mpr ⟨uv.1, h1, uv.2, h2, rfl⟩)
    rw [Finset.sum_congr rfl hmul_sum, hfib, Finset.sum_product]
  let F : (E → Fin M) → ℂ := fun x ↦ ∑ u ∈ S, f u * charAt hP E M u x
  let G : (E → Fin M) → ℂ := fun x ↦ ∑ v ∈ S, g v * charAt hP E M v x
  have hP_fg := discrete_parseval hP E hM_pos T (mulConv P f g) hT_bound
  have hP_ff := discrete_parseval hP E hM_pos T (mulConv P f f) hT_bound
  have hP_gg := discrete_parseval hP E hM_pos T (mulConv P g g) hT_bound
  have hfg_sum : (∑ x : E → Fin M, ‖F x‖ ^ 2 * ‖G x‖ ^ 2) =
      ((M ^ E.card : ℕ) : ℝ) * ∑ ν ∈ T, ‖mulConv P f g ν‖ ^ 2 := by
    rw [← hP_fg]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hprod_eq f g hf hg x, norm_mul, mul_pow]
  have hff_sum : (∑ x : E → Fin M, (‖F x‖ ^ 2) ^ 2) =
      ((M ^ E.card : ℕ) : ℝ) * ∑ ν ∈ T, ‖mulConv P f f ν‖ ^ 2 := by
    rw [← hP_ff]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hprod_eq f f hf hf x, norm_mul, mul_pow, sq]
  have hgg_sum : (∑ x : E → Fin M, (‖G x‖ ^ 2) ^ 2) =
      ((M ^ E.card : ℕ) : ℝ) * ∑ ν ∈ T, ‖mulConv P g g ν‖ ^ 2 := by
    rw [← hP_gg]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hprod_eq g g hg hg x, norm_mul, mul_pow, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (E → Fin M))
    (fun x ↦ ‖F x‖ ^ 2) (fun x ↦ ‖G x‖ ^ 2)
  rw [hfg_sum, hff_sum, hgg_sum] at hcs
  have hcard_pos : (0 : ℝ) < ((M ^ E.card : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

private noncomputable def box {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (N : ℕ) :
    Finset (integers P) :=
  (Fintype.piFinset (fun _ : E ↦ Finset.range (N + 1))).image (buildInt hP E)

private lemma mem_box_iff {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (N : ℕ)
    (ν : integers P) :
    ν ∈ box hP E N ↔
      (expEquiv hP ν).support ⊆ E ∧ ∀ p ∈ E, expEquiv hP ν p ≤ N := by
  classical
  simp only [box, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · by_contra hnot
      have h0 : expEquiv hP (buildInt hP E f) q = 0 := by
        rw [expEquiv_buildInt_apply, dite_eq_right hnot]
      exact (Finsupp.mem_support_iff.mp hq) h0
    · rw [expEquiv_buildInt_apply, dite_eq_left hq]
      exact Nat.lt_succ_iff.mp (hf ⟨q, hq⟩)
  · rintro ⟨hsupp, hle⟩
    refine ⟨fun p ↦ expEquiv hP ν p.1, fun p ↦ Nat.lt_succ_of_le (hle p.1 p.2), ?_⟩
    apply (expEquiv hP).injective
    ext q
    rw [expEquiv_buildInt_apply]
    split_ifs with hq
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hq (hsupp h)).symm

private lemma mem_box_of_mul_mem_box {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (N : ℕ)
    {u v : integers P} (huv : u * v ∈ box hP E N) :
    u ∈ box hP E N ∧ v ∈ box hP E N := by
  rw [mem_box_iff] at huv
  obtain ⟨hsupp, hle⟩ := huv
  rw [mem_box_iff, mem_box_iff]
  have hsub_u : (expEquiv hP u).support ⊆ E := fun p hp ↦ by
    apply hsupp
    rw [expEquiv_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
    have := Finsupp.mem_support_iff.mp hp; omega
  have hsub_v : (expEquiv hP v).support ⊆ E := fun p hp ↦ by
    apply hsupp
    rw [expEquiv_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
    have := Finsupp.mem_support_iff.mp hp; omega
  refine ⟨⟨hsub_u, fun p hp ↦ ?_⟩, ⟨hsub_v, fun p hp ↦ ?_⟩⟩
  · have := hle p hp; rw [expEquiv_mul, Finsupp.add_apply] at this; omega
  · have := hle p hp; rw [expEquiv_mul, Finsupp.add_apply] at this; omega

private noncomputable def dampWeight {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (ρ : ℝ)
    (ν : integers P) : ℝ :=
  if (expEquiv hP ν).support ⊆ E then ρ ^ (∑ p ∈ E, expEquiv hP ν p) else 0

private lemma dampWeight_nonneg {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ν : integers P) : 0 ≤ dampWeight hP E ρ ν := by
  unfold dampWeight; split_ifs <;> positivity

private lemma dampWeight_le_one {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ν : integers P) : dampWeight hP E ρ ν ≤ 1 := by
  unfold dampWeight; split_ifs
  · exact pow_le_one₀ hρ0 hρ1
  · exact zero_le_one

private lemma dampWeight_mul {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) (ρ : ℝ)
    (u v : integers P) :
    dampWeight hP E ρ (u * v) = dampWeight hP E ρ u * dampWeight hP E ρ v := by
  unfold dampWeight
  have hiff : (expEquiv hP (u * v)).support ⊆ E ↔
      (expEquiv hP u).support ⊆ E ∧ (expEquiv hP v).support ⊆ E := by
    constructor
    · intro h
      refine ⟨fun p hp ↦ h ?_, fun p hp ↦ h ?_⟩
      · rw [expEquiv_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Finsupp.mem_support_iff.mp hp; omega
      · rw [expEquiv_mul, Finsupp.mem_support_iff, Finsupp.add_apply]
        have := Finsupp.mem_support_iff.mp hp; omega
    · rintro ⟨hu, hv⟩ p hp
      rw [expEquiv_mul] at hp
      exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim (fun h ↦ hu h) (fun h ↦ hv h)
  by_cases h : (expEquiv hP (u * v)).support ⊆ E
  · obtain ⟨hu, hv⟩ := hiff.mp h
    rw [ite_eq_left h, ite_eq_left hu, ite_eq_left hv, ← pow_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [expEquiv_mul, Finsupp.add_apply]
  · rw [ite_eq_right h]
    by_cases hu : (expEquiv hP u).support ⊆ E
    · have hv : ¬ (expEquiv hP v).support ⊆ E := fun hv ↦ h (hiff.mpr ⟨hu, hv⟩)
      rw [ite_eq_left hu, ite_eq_right hv, mul_zero]
    · rw [ite_eq_right hu, zero_mul]

private lemma summable_dampWeight_sq {P : Set ℝ} (hP : IsPrimeSet P) (E : Finset P) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun ν : integers P ↦ (dampWeight hP E ρ ν) ^ 2) := by
  classical
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _)
    (c := ∏ _p ∈ E, (1 - ρ ^ 2)⁻¹) fun s ↦ ?_
  let sE : Finset (integers P) := s.filter fun ν ↦ (expEquiv hP ν).support ⊆ E
  have hs_eq : ∑ ν ∈ s, (dampWeight hP E ρ ν) ^ 2 =
      ∑ ν ∈ sE, (dampWeight hP E ρ ν) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun ν ↦ (expEquiv hP ν).support ⊆ E) s)]
    intro ν hν hnot
    have hns : ¬ (expEquiv hP ν).support ⊆ E :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨hν, h⟩)
    simp [dampWeight, hns]
  rw [hs_eq]
  let N : ℕ := sE.sup fun ν ↦ E.sup fun p ↦ expEquiv hP ν p
  have hsE_sub : sE ⊆ box hP E N := fun ν hν ↦ by
    rw [mem_box_iff]
    refine ⟨(Finset.mem_filter.mp hν).2, fun p hp ↦ ?_⟩
    exact (Finset.le_sup (f := fun q ↦ expEquiv hP ν q) hp).trans
      (Finset.le_sup (f := fun w ↦ E.sup fun q ↦ expEquiv hP w q) hν)
  calc ∑ ν ∈ sE, (dampWeight hP E ρ ν) ^ 2
      ≤ ∑ ν ∈ box hP E N, (dampWeight hP E ρ ν) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsE_sub fun _ _ _ ↦ sq_nonneg _
    _ = ∑ f ∈ Fintype.piFinset (fun _ : E ↦ Finset.range (N + 1)),
          ∏ p : E, (ρ ^ 2) ^ (f p) := by
        rw [box, Finset.sum_image (fun _ _ _ _ h ↦ buildInt_injective hP E h)]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hsupp : (expEquiv hP (buildInt hP E f)).support ⊆ E := fun q hq ↦ by
          by_contra hnot
          have h0 : expEquiv hP (buildInt hP E f) q = 0 := by
            rw [expEquiv_buildInt_apply, dite_eq_right hnot]
          exact (Finsupp.mem_support_iff.mp hq) h0
        rw [dampWeight, ite_eq_left hsupp, ← pow_mul, mul_comm _ 2, pow_mul]
        have hsum : ∑ p ∈ E, expEquiv hP (buildInt hP E f) p = ∑ p : E, f p := by
          rw [← Finset.sum_coe_sort E]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [expEquiv_buildInt_apply, dite_eq_left p.2]
        rw [hsum, Finset.prod_pow_eq_pow_sum]
    _ = ∏ _p : E, ∑ k ∈ Finset.range (N + 1), (ρ ^ 2) ^ k :=
        (Finset.prod_univ_sum (fun _ : E ↦ Finset.range (N + 1))
          (fun _ k ↦ (ρ ^ 2) ^ k)).symm
    _ ≤ ∏ _p : E, (1 - ρ ^ 2)⁻¹ := by
        refine Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ2_nn _) fun _ _ ↦ ?_
        rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ2_lt), geom_sum_mul_neg]
        linarith [pow_nonneg hρ2_nn (N + 1)]
    _ = ∏ _p ∈ E, (1 - ρ ^ 2)⁻¹ := Finset.prod_coe_sort E (fun _ ↦ (1 - ρ ^ 2)⁻¹)

private lemma mulConv_finite_set_cs_le {P : Set ℝ} (hP : IsPrimeSet P)
    {a r : integers P → ℂ}
    (ha : MemHardyH2 P a) (ha2 : MemHardyH2 P (mulConv P a a))
    (hr2 : MemHardyH2 P (mulConv P (fun ν ↦ (‖r ν‖ : ℂ)) (fun ν ↦ (‖r ν‖ : ℂ))))
    (F : Finset (integers P)) :
    (∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2) ^ 2 ≤
      (∑' ν : integers P, ‖mulConv P a a ν‖ ^ 2) *
        (∑' ν : integers P,
          ‖mulConv P (fun μ ↦ (‖r μ‖ : ℂ))
            (fun μ ↦ (‖r μ‖ : ℂ)) ν‖ ^ 2) := by
  classical
  let A2 : ℝ := ∑' ν : integers P, ‖mulConv P a a ν‖ ^ 2
  let R2 : ℝ := ∑' ν : integers P,
    ‖mulConv P (fun ν ↦ (‖r ν‖ : ℂ)) (fun ν ↦ (‖r ν‖ : ℂ)) ν‖ ^ 2
  have hA2_nn : 0 ≤ A2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hR2_nn : 0 ≤ R2 := tsum_nonneg fun _ ↦ sq_nonneg _
  let E : Finset P := F.biUnion fun ν ↦ (expEquiv hP ν).support
  have hF_supp : ∀ ν ∈ F, (expEquiv hP ν).support ⊆ E :=
    fun ν hν ↦ Finset.subset_biUnion_of_mem (fun ν ↦ (expEquiv hP ν).support) hν
  have hdamped : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      (∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2) ^ 2 ≤ A2 * R2 := by
    intro ρ hρ0 hρ1
    have hsum_aw : Summable (fun ν : integers P ↦ ‖a ν‖ * dampWeight hP E ρ ν) := by
      refine ((ha.add (summable_dampWeight_sq hP E hρ0 hρ1)).mul_left
        (1 / 2 : ℝ)).of_nonneg_of_le
        (fun ν ↦ mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 ν)) fun ν ↦ ?_
      have hsq : 0 ≤ (‖a ν‖ - dampWeight hP E ρ ν) ^ 2 := sq_nonneg _
      linarith
    let S_a : ℝ := ∑' ν : integers P, ‖a ν‖ * dampWeight hP E ρ ν
    have hSa_nn : 0 ≤ S_a := tsum_nonneg fun ν ↦
      mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 ν)
    have hstep : ∀ δ : ℝ, 0 < δ →
        (∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2) ^ 2 ≤
          (A2 + δ) * R2 := by
      intro δ hδ
      let η : ℝ := Real.sqrt δ / (2 * (S_a + 1))
      have hη_pos : 0 < η := by positivity
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hsum_aw.hasSum η hη_pos
      let JE : Finset (integers P) := J.filter fun ν ↦ (expEquiv hP ν).support ⊆ E
      let N₀ : ℕ := max (F.sup fun ν ↦ E.sup fun p ↦ expEquiv hP ν p)
        (JE.sup fun ν ↦ E.sup fun p ↦ expEquiv hP ν p)
      let N : ℕ := 2 * N₀ + 2
      have hF_box : F ⊆ box hP E N := fun ν hν ↦ by
        rw [mem_box_iff]
        refine ⟨hF_supp ν hν, fun p hp ↦ ?_⟩
        have h1 : expEquiv hP ν p ≤ F.sup fun w ↦ E.sup fun q ↦ expEquiv hP w q :=
          (Finset.le_sup (f := fun q ↦ expEquiv hP ν q) hp).trans
            (Finset.le_sup (f := fun w ↦ E.sup fun q ↦ expEquiv hP w q) hν)
        omega
      have hJE_half : JE ⊆ box hP E (N / 2) := fun ν hν ↦ by
        rw [mem_box_iff]
        refine ⟨(Finset.mem_filter.mp hν).2, fun p hp ↦ ?_⟩
        have h1 : expEquiv hP ν p ≤ JE.sup fun w ↦ E.sup fun q ↦ expEquiv hP w q :=
          (Finset.le_sup (f := fun q ↦ expEquiv hP ν q) hp).trans
            (Finset.le_sup (f := fun w ↦ E.sup fun q ↦ expEquiv hP w q) hν)
        omega
      let S : Finset (integers P) := box hP E N
      let fN : integers P → ℂ :=
        fun ν ↦ if ν ∈ S then a ν * (dampWeight hP E ρ ν : ℂ) else 0
      let gN : integers P → ℂ :=
        fun ν ↦ if ν ∈ S then r ν * (dampWeight hP E ρ ν : ℂ) else 0
      let T : Finset (integers P) := S.image₂ (· * ·) S
      have hcs := mulConv_finite_support_cs hP S fN gN
        (fun ν h ↦ ite_eq_right h) (fun ν h ↦ ite_eq_right h)
      have hF_sub_T : F ⊆ T := fun ν hν ↦ by
        have h1S : (1 : integers P) ∈ S := by
          rw [mem_box_iff]; simp [expEquiv]
        exact Finset.mem_image₂.mpr ⟨ν, hF_box hν, 1, h1S, mul_one ν⟩
      have hconv_on_S : ∀ (x y : integers P → ℂ) (ν : integers P), ν ∈ S →
          mulConv P (fun μ ↦ if μ ∈ S then x μ * (dampWeight hP E ρ μ : ℂ) else 0)
            (fun μ ↦ if μ ∈ S then y μ * (dampWeight hP E ρ μ : ℂ) else 0) ν =
          mulConv P x y ν * (dampWeight hP E ρ ν : ℂ) := by
        intro x y ν hν
        rw [mulConv_eq_sum hP, mulConv_eq_sum hP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        have hmul : uv.1 * uv.2 = ν := (finite_mulFiber hP ν).mem_toFinset.mp huv
        obtain ⟨huS, hvS⟩ := mem_box_of_mul_mem_box hP E N (hmul.symm ▸ hν)
        rw [ite_eq_left huS, ite_eq_left hvS, ← hmul, dampWeight_mul, Complex.ofReal_mul]
        ring
      have hlhs : ∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2 ≤
          ∑ ν ∈ T, ‖mulConv P fN gN ν‖ ^ 2 := by
        calc ∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2
            = ∑ ν ∈ F, ‖mulConv P fN gN ν‖ ^ 2 := by
              refine Finset.sum_congr rfl fun ν hν ↦ ?_
              rw [hconv_on_S a r ν (hF_box hν), norm_mul, mul_pow, Complex.norm_real,
                Real.norm_of_nonneg (dampWeight_nonneg hP E hρ0 ν)]
          _ ≤ ∑ ν ∈ T, ‖mulConv P fN gN ν‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hF_sub_T fun _ _ _ ↦ sq_nonneg _
      have hrhs_g : ∑ ν ∈ T, ‖mulConv P gN gN ν‖ ^ 2 ≤ R2 := by
        refine (Finset.sum_le_sum fun ν _ ↦ ?_).trans
          (hr2.sum_le_tsum T fun _ _ ↦ sq_nonneg _)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [mulConv_eq_sum hP, mulConv_eq_sum hP]
        have hreal : (∑ uv ∈ (finite_mulFiber hP ν).toFinset,
            (‖r uv.1‖ : ℂ) * (‖r uv.2‖ : ℂ)) =
            ((∑ uv ∈ (finite_mulFiber hP ν).toFinset,
              ‖r uv.1‖ * ‖r uv.2‖ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hreal, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
        rw [norm_mul]
        have hgn : ∀ μ : integers P, ‖gN μ‖ ≤ ‖r μ‖ := fun μ ↦ by
          dsimp only [gN]; split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dampWeight_nonneg hP E hρ0 μ)]
            exact mul_le_of_le_one_right (norm_nonneg _) (dampWeight_le_one hP E hρ0 hρ1.le μ)
          · rw [norm_zero]; exact norm_nonneg _
        exact mul_le_mul (hgn uv.1) (hgn uv.2) (norm_nonneg _) (norm_nonneg _)
      have hS_sub_T : S ⊆ T := fun ν hν ↦ by
        have h1S : (1 : integers P) ∈ S := by rw [mem_box_iff]; simp [expEquiv]
        exact Finset.mem_image₂.mpr ⟨ν, hν, 1, h1S, mul_one ν⟩
      have hff_split : ∑ ν ∈ T, ‖mulConv P fN fN ν‖ ^ 2 =
          (∑ ν ∈ S, ‖mulConv P fN fN ν‖ ^ 2) +
            (∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ^ 2) := by
        rw [← Finset.sum_sdiff hS_sub_T, add_comm]
      have hff_in : ∑ ν ∈ S, ‖mulConv P fN fN ν‖ ^ 2 ≤ A2 := by
        refine (Finset.sum_le_sum fun ν hν ↦ ?_).trans
          (ha2.sum_le_tsum S fun _ _ ↦ sq_nonneg _)
        rw [hconv_on_S a a ν hν, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (dampWeight_nonneg hP E hρ0 ν)]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (dampWeight_nonneg hP E hρ0 ν) (dampWeight_le_one hP E hρ0 hρ1.le ν))
      have hff_out : ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ^ 2 ≤ δ := by
        have hsq_le : ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ^ 2 ≤
            (∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
        let B_tail : Finset (integers P) := S \ box hP E (N / 2)
        have htail_le : ∑ ν ∈ B_tail, ‖a ν‖ * dampWeight hP E ρ ν ≤ η := by
          let U : Finset (integers P) := J ∪ B_tail
          have hdisj : Disjoint J B_tail := Finset.disjoint_left.mpr fun ν hνJ hνB ↦ by
            have hνS : ν ∈ S := (Finset.mem_sdiff.mp hνB).1
            have hν_not : ν ∉ box hP E (N / 2) := (Finset.mem_sdiff.mp hνB).2
            have hνJE : ν ∈ JE :=
              Finset.mem_filter.mpr ⟨hνJ, ((mem_box_iff hP E N ν).mp hνS).1⟩
            exact hν_not (hJE_half hνJE)
          have hJU : ∑ ν ∈ J, ‖a ν‖ * dampWeight hP E ρ ν +
              ∑ ν ∈ B_tail, ‖a ν‖ * dampWeight hP E ρ ν ≤ S_a := by
            rw [← Finset.sum_union hdisj]
            exact hsum_aw.sum_le_tsum U fun _ _ ↦
              mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 _)
          have hJ_close : S_a - ∑ ν ∈ J, ‖a ν‖ * dampWeight hP E ρ ν < η := by
            have hdist := hJ J (Finset.Subset.refl J)
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
              (hsum_aw.sum_le_tsum J fun _ _ ↦
                mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 _)))] at hdist
            exact hdist
          linarith
        have hnorm_sum : ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ≤
            2 * S_a * ∑ ν ∈ B_tail, ‖a ν‖ * dampWeight hP E ρ ν := by
          have hfn_norm : ∀ μ : integers P, ‖fN μ‖ =
              if μ ∈ S then ‖a μ‖ * dampWeight hP E ρ μ else 0 := fun μ ↦ by
            dsimp only [fN]; split_ifs
            · rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (dampWeight_nonneg hP E hρ0 μ)]
            · rw [norm_zero]
          have hstep1 : ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ≤
              ∑ uv ∈ (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 ∈ T \ S),
                ‖fN uv.1‖ * ‖fN uv.2‖ := by
            have hfib : ∀ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ≤
                ∑ uv ∈ (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 = ν),
                  ‖fN uv.1‖ * ‖fN uv.2‖ := fun ν _ ↦ by
              rw [mulConv_eq_sum hP]
              have hsub : (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 = ν) ⊆
                  (finite_mulFiber hP ν).toFinset := fun uv huv ↦
                (finite_mulFiber hP ν).mem_toFinset.mpr (Finset.mem_filter.mp huv).2
              rw [← Finset.sum_subset hsub (fun uv huv hnot ↦ by
                have hmul : uv.1 * uv.2 = ν := (finite_mulFiber hP ν).mem_toFinset.mp huv
                by_cases h1 : uv.1 ∈ S
                · have h2 : uv.2 ∉ S := fun h2 ↦
                    hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hmul⟩)
                  simp [fN, h2]
                · simp [fN, h1])]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
              rw [norm_mul]
            refine (Finset.sum_le_sum hfib).trans_eq ?_
            have hpart := Finset.sum_fiberwise_of_maps_to
              (s := (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 ∈ T \ S)) (t := T \ S)
              (g := fun uv : integers P × integers P ↦ uv.1 * uv.2)
              (f := fun uv ↦ ‖fN uv.1‖ * ‖fN uv.2‖)
              (fun uv huv ↦ (Finset.mem_filter.mp huv).2)
            rw [← hpart]
            refine Finset.sum_congr rfl fun ν hν ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext uv; simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hν⟩, h2⟩,
              fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
          have hsub_union : (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 ∈ T \ S) ⊆
              (S ×ˢ B_tail) ∪ (B_tail ×ˢ S) := by
            intro uv huv
            obtain ⟨hprod, hTS⟩ := Finset.mem_filter.mp huv
            obtain ⟨huS, hvS⟩ := Finset.mem_product.mp hprod
            have hnotS : uv.1 * uv.2 ∉ S := (Finset.mem_sdiff.mp hTS).2
            have hnot_both : ¬ (uv.1 ∈ box hP E (N / 2) ∧ uv.2 ∈ box hP E (N / 2)) := by
              rintro ⟨huH, hvH⟩
              apply hnotS
              rw [mem_box_iff] at huH hvH ⊢
              refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
              · rw [expEquiv_mul] at hp
                exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim
                  (fun h ↦ huH.1 h) (fun h ↦ hvH.1 h)
              · rw [expEquiv_mul, Finsupp.add_apply]
                have h1 := huH.2 p hp
                have h2 := hvH.2 p hp
                omega
            by_cases huH : uv.1 ∈ box hP E (N / 2)
            · have hvH : uv.2 ∉ box hP E (N / 2) := fun h ↦ hnot_both ⟨huH, h⟩
              exact Finset.mem_union_left _ (Finset.mem_product.mpr
                ⟨huS, Finset.mem_sdiff.mpr ⟨hvS, hvH⟩⟩)
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_sdiff.mpr ⟨huS, huH⟩, hvS⟩)
          have hS_le : ∑ u ∈ S, ‖fN u‖ ≤ S_a := by
            refine (Finset.sum_congr rfl fun u hu ↦
              by rw [hfn_norm, ite_eq_left hu]).trans_le ?_
            exact hsum_aw.sum_le_tsum S fun _ _ ↦
              mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 _)
          have hBt_eq :
              ∑ u ∈ B_tail, ‖fN u‖ = ∑ u ∈ B_tail, ‖a u‖ * dampWeight hP E ρ u :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [hfn_norm, ite_eq_left (Finset.mem_sdiff.mp hu).1]
          calc ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖
              ≤ ∑ uv ∈ (S ×ˢ S).filter (fun uv ↦ uv.1 * uv.2 ∈ T \ S),
                  ‖fN uv.1‖ * ‖fN uv.2‖ := hstep1
            _ ≤ ∑ uv ∈ (S ×ˢ B_tail) ∪ (B_tail ×ˢ S), ‖fN uv.1‖ * ‖fN uv.2‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
            _ ≤ (∑ uv ∈ S ×ˢ B_tail, ‖fN uv.1‖ * ‖fN uv.2‖) +
                  (∑ uv ∈ B_tail ×ˢ S, ‖fN uv.1‖ * ‖fN uv.2‖) := by
                have hun := Finset.sum_union_inter (s₁ := S ×ˢ B_tail) (s₂ := B_tail ×ˢ S)
                  (f := fun uv : integers P × integers P ↦ ‖fN uv.1‖ * ‖fN uv.2‖)
                have hnn : 0 ≤ ∑ uv ∈ (S ×ˢ B_tail) ∩ (B_tail ×ˢ S),
                    ‖fN uv.1‖ * ‖fN uv.2‖ :=
                  Finset.sum_nonneg fun _ _ ↦ by positivity
                linarith
            _ = (∑ u ∈ S, ‖fN u‖) * (∑ v ∈ B_tail, ‖fN v‖) +
                  (∑ u ∈ B_tail, ‖fN u‖) * (∑ v ∈ S, ‖fN v‖) := by
                rw [Finset.sum_product, Finset.sum_product]
                dsimp only
                rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
            _ ≤ S_a * (∑ v ∈ B_tail, ‖a v‖ * dampWeight hP E ρ v) +
                  (∑ u ∈ B_tail, ‖a u‖ * dampWeight hP E ρ u) * S_a := by
                rw [hBt_eq]
                exact add_le_add
                  (mul_le_mul_of_nonneg_right hS_le
                    (Finset.sum_nonneg fun _ _ ↦
                      mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 _)))
                  (mul_le_mul_of_nonneg_left hS_le
                    (Finset.sum_nonneg fun _ _ ↦
                      mul_nonneg (norm_nonneg _) (dampWeight_nonneg hP E hρ0 _)))
            _ = 2 * S_a * ∑ ν ∈ B_tail, ‖a ν‖ * dampWeight hP E ρ ν := by ring
        have hbound_sq : (∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖) ^ 2 ≤ δ := by
          have h1 : ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖ ≤ Real.sqrt δ := by
            calc ∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖
                ≤ 2 * S_a * ∑ ν ∈ B_tail, ‖a ν‖ * dampWeight hP E ρ ν := hnorm_sum
              _ ≤ 2 * S_a * η := mul_le_mul_of_nonneg_left htail_le (by positivity)
              _ ≤ 2 * (S_a + 1) * η := by nlinarith
              _ = Real.sqrt δ := by
                  dsimp only [η]
                  field_simp [(by positivity : (2 * (S_a + 1) : ℝ) ≠ 0)]
          calc (∑ ν ∈ T \ S, ‖mulConv P fN fN ν‖) ^ 2
              ≤ (Real.sqrt δ) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1 2
            _ = δ := Real.sq_sqrt hδ.le
        exact hsq_le.trans hbound_sq
      have hrhs_f : ∑ ν ∈ T, ‖mulConv P fN fN ν‖ ^ 2 ≤ A2 + δ := by
        rw [hff_split]; linarith
      calc (∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2) ^ 2
          ≤ (∑ ν ∈ T, ‖mulConv P fN gN ν‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hlhs 2
        _ ≤ (∑ ν ∈ T, ‖mulConv P fN fN ν‖ ^ 2) *
              (∑ ν ∈ T, ‖mulConv P gN gN ν‖ ^ 2) := hcs
        _ ≤ (A2 + δ) * R2 :=
            mul_le_mul hrhs_f hrhs_g (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (R2 + 1) := by positivity
    have h1 := hstep (ε / (R2 + 1)) hδ
    have h2 : ε / (R2 + 1) * R2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  let φ : ℝ → ℝ :=
    fun ρ ↦ (∑ ν ∈ F, ‖mulConv P a r ν‖ ^ 2 * (dampWeight hP E ρ ν) ^ 2) ^ 2
  have hφ_eq : ∀ ρ : ℝ, φ ρ =
      (∑ ν ∈ F,
        ‖mulConv P a r ν‖ ^ 2 *
          (ρ ^ (∑ p ∈ E, expEquiv hP ν p)) ^ 2) ^ 2 := fun ρ ↦ by
    dsimp only [φ]
    congr 1
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [dampWeight, ite_eq_left (hF_supp ν hν)]
  have hφ_cont : Continuous φ := by
    rw [funext hφ_eq]
    fun_prop
  have hφ_tend : Tendsto φ (𝓝[<] (1 : ℝ)) (𝓝 (φ 1)) :=
    hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_ev : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), φ ρ ≤ A2 * R2 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ρ hρ
    exact hdamped ρ hρ.1.le hρ.2
  have hφ1 : φ 1 ≤ A2 * R2 := le_of_tendsto hφ_tend hφ_ev
  simpa [hφ_eq] using hφ1

end MultiplicativeCauchySchwarz

/-- **Signed multiplicative Cauchy--Schwarz criterion for outerness**: if $a, a \star a, b,
|b| \star |b| \in \mathcal{H}_P^2$ and $a \star b = \delta_1$, then $a$ is outer in
$\mathcal{H}_P^2$. -/
theorem isOuter_of_mulConv_eq_deltaOne {P : Set ℝ} (hP : IsPrimeSet P) {a b : integers P → ℂ}
    (ha : MemHardyH2 P a) (ha2 : MemHardyH2 P (mulConv P a a))
    (_hb : MemHardyH2 P b) (hab : mulConv P a b = deltaOne P)
    (hb2 : MemHardyH2 P
      (mulConv P (fun ν ↦ (‖b ν‖ : ℂ)) (fun ν ↦ (‖b ν‖ : ℂ)))) :
    IsOuter hP a := by
  classical
  refine ⟨ha, fun ε hε ↦ ?_⟩
  let absB : integers P → ℂ := fun μ ↦ (‖b μ‖ : ℂ)
  let A2 : ℝ := ∑' ν : integers P, ‖mulConv P a a ν‖ ^ 2
  have hA2_nn : 0 ≤ A2 := tsum_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := ε ^ 4 / (A2 + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hb2.hasSum δ hδ_pos
  let S : Finset (integers P) :=
    K.biUnion fun ν ↦ (finite_mulFiber hP ν).toFinset.image Prod.fst
  let p : integers P →₀ ℂ := Finsupp.onFinset S (fun ν ↦ if ν ∈ S then b ν else 0)
    fun ν hν ↦ by by_contra hnot; exact hν (ite_eq_right hnot)
  let r : integers P → ℂ := fun ν ↦ if ν ∈ S then 0 else b ν
  let absR : integers P → ℂ := fun μ ↦ (‖r μ‖ : ℂ)
  have hdiff : ∀ ν : integers P,
      mulConv P a p ν - deltaOne P ν = -mulConv P a r ν := fun ν ↦ by
    have hpr : ∀ μ : integers P, (p μ : ℂ) + r μ = b μ := fun μ ↦ by
      simp only [p, r, Finsupp.onFinset_apply]; split_ifs <;> simp
    have hsum : mulConv P a p ν + mulConv P a r ν = mulConv P a b ν := by
      rw [mulConv_eq_sum hP, mulConv_eq_sum hP, mulConv_eq_sum hP, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [← mul_add, hpr uv.2]
    have habν : mulConv P a b ν = deltaOne P ν := congrFun hab ν
    linear_combination hsum + habν
  have hr_le : ∀ ν : integers P,
      ‖mulConv P absR absR ν‖ ≤ ‖mulConv P absB absB ν‖ := fun ν ↦ by
    rw [mulConv_eq_sum hP, mulConv_eq_sum hP]
    have hreal : ∀ (g : integers P → ℂ),
        ‖∑ uv ∈ (finite_mulFiber hP ν).toFinset,
            (‖g uv.1‖ : ℂ) * (‖g uv.2‖ : ℂ)‖ =
          ∑ uv ∈ (finite_mulFiber hP ν).toFinset, ‖g uv.1‖ * ‖g uv.2‖ := fun g ↦ by
      have : (∑ uv ∈ (finite_mulFiber hP ν).toFinset,
            (‖g uv.1‖ : ℂ) * (‖g uv.2‖ : ℂ)) =
          ((∑ uv ∈ (finite_mulFiber hP ν).toFinset,
            ‖g uv.1‖ * ‖g uv.2‖ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    change
      ‖∑ uv ∈ (finite_mulFiber hP ν).toFinset, (‖r uv.1‖ : ℂ) * (‖r uv.2‖ : ℂ)‖ ≤
        ‖∑ uv ∈ (finite_mulFiber hP ν).toFinset, (‖b uv.1‖ : ℂ) * (‖b uv.2‖ : ℂ)‖
    rw [hreal r, hreal b]
    refine Finset.sum_le_sum fun uv _ ↦ ?_
    have hrn : ∀ μ : integers P, ‖r μ‖ ≤ ‖b μ‖ := fun μ ↦ by
      dsimp only [r]; split_ifs <;> simp
    exact mul_le_mul (hrn uv.1) (hrn uv.2) (norm_nonneg _) (norm_nonneg _)
  have hr2 : MemHardyH2 P (mulConv P absR absR) :=
    hb2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ν ↦
      pow_le_pow_left₀ (norm_nonneg _) (hr_le ν) 2
  have hr_zero_K : ∀ ν ∈ K, mulConv P absR absR ν = 0 := fun ν hν ↦ by
    rw [mulConv_eq_sum hP]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huS : uv.1 ∈ S :=
      Finset.mem_biUnion.mpr ⟨ν, hν, Finset.mem_image.mpr ⟨uv, huv, rfl⟩⟩
    simp [absR, r, huS]
  let R2 : ℝ := ∑' ν : integers P, ‖mulConv P absR absR ν‖ ^ 2
  have hR2_lt : R2 < δ := by
    have hK_close : (∑' ν : integers P, ‖mulConv P absB absB ν‖ ^ 2) -
        ∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2 < δ := by
      have hdist := hK K (Finset.Subset.refl K)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hb2.sum_le_tsum K fun _ _ ↦ sq_nonneg _))] at hdist
      exact hdist
    have hR2_le : R2 ≤ (∑' ν : integers P, ‖mulConv P absB absB ν‖ ^ 2) -
        ∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2 := by
      have hfin : ∀ F : Finset (integers P),
          (∑ ν ∈ F, ‖mulConv P absR absR ν‖ ^ 2) +
            (∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2) ≤
          ∑' ν : integers P, ‖mulConv P absB absB ν‖ ^ 2 := fun F ↦ by
        have hF_eq : ∑ ν ∈ F, ‖mulConv P absR absR ν‖ ^ 2 =
            ∑ ν ∈ F \ K, ‖mulConv P absR absR ν‖ ^ 2 := by
          rw [← Finset.sum_subset Finset.sdiff_subset]
          intro ν hν hnot
          have hνK : ν ∈ K := by
            by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hν, h⟩)
          simp [hr_zero_K ν hνK]
        rw [hF_eq]
        have hFK_le : ∑ ν ∈ F \ K, ‖mulConv P absR absR ν‖ ^ 2 ≤
            ∑ ν ∈ F \ K, ‖mulConv P absB absB ν‖ ^ 2 :=
          Finset.sum_le_sum fun ν _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hr_le ν) 2
        calc (∑ ν ∈ F \ K, ‖mulConv P absR absR ν‖ ^ 2) +
              (∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2)
            ≤ (∑ ν ∈ F \ K, ‖mulConv P absB absB ν‖ ^ 2) +
                (∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2) :=
              add_le_add hFK_le le_rfl
          _ = ∑ ν ∈ (F \ K) ∪ K, ‖mulConv P absB absB ν‖ ^ 2 :=
              (Finset.sum_union Finset.sdiff_disjoint).symm
          _ ≤ ∑' ν : integers P, ‖mulConv P absB absB ν‖ ^ 2 :=
              hb2.sum_le_tsum ((F \ K) ∪ K) fun _ _ ↦ sq_nonneg _
      have hle_sub : ∀ F : Finset (integers P),
          ∑ ν ∈ F, ‖mulConv P absR absR ν‖ ^ 2 ≤
            (∑' ν : integers P, ‖mulConv P absB absB ν‖ ^ 2) -
            ∑ ν ∈ K, ‖mulConv P absB absB ν‖ ^ 2 := fun F ↦
        le_sub_iff_add_le.mpr (hfin F)
      exact hr2.tsum_le_of_sum_le hle_sub
    exact hR2_le.trans_lt hK_close
  have hsum_ar : Summable (fun ν : integers P ↦ ‖mulConv P a r ν‖ ^ 2) := by
    refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := Real.sqrt (A2 * R2)) fun F ↦ ?_
    have hcs := mulConv_finite_set_cs_le hP ha ha2 hr2 F
    exact Real.le_sqrt_of_sq_le hcs
  have htsum_ar : (∑' ν : integers P, ‖mulConv P a r ν‖ ^ 2) ≤ Real.sqrt (A2 * R2) :=
    hsum_ar.tsum_le_of_sum_le fun F ↦
      Real.le_sqrt_of_sq_le (mulConv_finite_set_cs_le hP ha ha2 hr2 F)
  refine ⟨p, ?_, ?_⟩
  · refine hsum_ar.congr fun ν ↦ ?_
    rw [hdiff ν, norm_neg]
  · have heq : (∑' ν : integers P, ‖mulConv P a p ν - deltaOne P ν‖ ^ 2) =
        ∑' ν : integers P, ‖mulConv P a r ν‖ ^ 2 :=
      tsum_congr fun ν ↦ by rw [hdiff ν, norm_neg]
    rw [heq]
    refine htsum_ar.trans_lt ?_
    rw [Real.sqrt_lt' (by positivity)]
    have hR2_nn : 0 ≤ R2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hmul_lt : A2 * R2 < (A2 + 1) * δ := by
      calc A2 * R2 ≤ (A2 + 1) * R2 := by nlinarith
        _ < (A2 + 1) * δ := mul_lt_mul_of_pos_left hR2_lt (by positivity)
    have hδ_eq : (A2 + 1) * δ = (ε ^ 2) ^ 2 := by
      dsimp only [δ]
      field_simp [(by positivity : (A2 + 1 : ℝ) ≠ 0)]
    linarith

/-! ### 3. Character Twists and Helson's Conjecture for Beurling Systems -/

/-- A completely multiplicative unimodular character $\chi : \mathbb{N}_P \to \mathbb{T}$ on a
Beurling integer submonoid $\mathbb{N}_P$. -/
def IsUnitChar (P : Set ℝ) (χ : integers P → ℂ) : Prop :=
  χ 1 = 1 ∧ (∀ u v : integers P, χ (u * v) = χ u * χ v) ∧
    ∀ ν : integers P, ‖χ ν‖ = 1

/-- Helson's nonvanishing property for a Beurling prime sequence $q$: for every outer element
$a \in \mathcal{H}_q^2$ and every unimodular character $\chi : \mathbb{N}_q \to \mathbb{T}$, the
twisted generalized Dirichlet series $\sum \chi(\nu_n) a(\nu_n) \nu_n^{-s}$ has no zeros in its
open half-plane of convergence $\{\mathrm{Re}(s) > \sigma_c\}$. -/
def HelsonPropertyFor {q : ℕ → ℝ} (hq : IsPrimeSeq q) : Prop :=
  ∀ {a : integers (Set.range q) → ℂ}, IsOuter hq.isPrimeSet_range a →
    ∀ {χ : integers (Set.range q) → ℂ}, IsUnitChar (Set.range q) χ →
      ∀ {s : ℂ},
        genAbscissaConv
          (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
          (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ (fun ν ↦ χ ν * a ν)) <
            (s.re : EReal) →
        genDirichletSum
          (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
          (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
            (fun ν ↦ χ ν * a ν)) s ≠ 0

/-- Specialization of `HelsonPropertyFor` to the trivial character $\chi \equiv 1$. -/
theorem HelsonPropertyFor.genDirichletSum_ne_zero_of_trivialChar {q : ℕ → ℝ}
    {hq : IsPrimeSeq q} (hhelson : HelsonPropertyFor hq) {a : integers (Set.range q) → ℂ}
    (ha : IsOuter hq.isPrimeSet_range a) {s : ℂ}
    (hs : genAbscissaConv
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ a) < (s.re : EReal)) :
    genDirichletSum
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ a) s ≠ 0 := by
  have htriv : IsUnitChar (Set.range q) (fun _ ↦ 1) :=
    ⟨rfl, fun _ _ ↦ (one_mul 1).symm, fun _ ↦ norm_one⟩
  simpa using hhelson ha htriv (by simpa using hs)

/-- **Helson's conjecture for Bohr-spaced Beurling prime systems**: every Beurling prime sequence
$q$ whose frequency sequence $\lambda_n = \log \nu_n$ satisfies Bohr's condition satisfies
`HelsonPropertyFor hq`. -/
def HelsonConjecture : Prop :=
  ∀ {q : ℕ → ℝ} (hq : IsPrimeSeq q),
    SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n)) →
    HelsonPropertyFor hq

/-- Extraction of `HelsonPropertyFor hq` from `HelsonConjecture`. -/
theorem HelsonConjecture.helsonPropertyFor (hhelson : HelsonConjecture) {q : ℕ → ℝ}
    (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))) :
    HelsonPropertyFor hq :=
  hhelson hq hbohr

end Papers.arxiv_2301_11782
