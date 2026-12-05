module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Papers.arxiv_2312_17299.CenterMinimalPrimes

/-!
# Counterexamples for Statement Boundary Conditions (`arXiv:2312.17299v1`)

Machine-checked counterexamples on genuine carriers satisfying all standing assumptions of
V. V. Bavula, *The minimal primes of localizations of rings* (`arXiv:2312.17299v1`), documenting
the five boundary conditions recorded in `Papers/arxiv_2312_17299/README.md`
(`## Formalization Notes`):

1. **Theorem 3.9 (, `(2 → 1)`)**: `disproof_thm_3_9_two_imp_one_unminimized` on
   the Calkin pullback subring $R \subseteq C[x] \times
   \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^{(\mathbb{N})})$.
2. **Equation (10) (, `main.tex:2745-2751`)**:
   `disproof_eq_RqqkZ_1_unrestricted_prime_localization` on $R = \mathbb{Q} \times \mathbb{Q}$.
3. **Proposition 5.1(3)**: `disproof_prop_5_1_3_unconditional` on
   $R = \mathbb{Z}$.
4. **Lemma 5.2(4, 5) (, finite $n \ge 1$)**: `disproof_lemma_5_2_4_5_finite` via
   $u = x_0 \prod_{j \neq 0} z_j \in Z(A_n) \setminus P_n$.
5. **Corollary 5.5(3)**: `disproof_cor_5_5_3_unrestricted_minimalPrimes` on
   $R = \mathbb{Q} \times \mathbb{Q}$.

## Main declarations

`CalkinRatAlg`, `instIsSimpleRingCalkinRatAlg`, `isPrimeRing_polynomial_of_isPrimeRing`,
`instIsPrimeRingPolynomialCalkinRatAlg`, `calkinPullbackRing`, `mem_calkinPullbackRing_iff`,
`calkinPullbackFstHom`, `calkinPullbackSndHom`, `calkinPullbackPrimeFst`,
`calkinPullbackPrimeSnd`, `isSemiprimeRing_calkinPullbackRing`,
`minimalPrimes_calkinPullbackRing`, `fredholmSurjSubmonoid`, `calkinPullbackDenomSet`,
`mem_calkinPullbackDenomSet_iff`, `isLeftDenominatorSet_calkinPullbackDenomSet`,
`instOreSetCalkinPullbackDenomSet`, `minDisjoint_calkinPullbackDenomSet`,
`calkinPullbackLocEquivPolynomial`, `disproof_thm_3_9_two_imp_one_unminimized`,
`disproof_eq_RqqkZ_1_unrestricted_prime_localization`, `disproof_prop_5_1_3_unconditional`,
`disproof_lemma_5_2_4_5_finite`, `disproof_cor_5_5_3_unrestricted_minimalPrimes`.
-/

public noncomputable section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors Papers.arxiv_2312_17299
open OreLocalization

local instance instIsPrimeMinimalPrimeValErrata {A : Type*} [CommSemiring A]
    (q : minimalPrimes A) : q.1.IsPrime := q.2.isPrime

private lemma mem_mapTwoSidedIdeal_iff_mapLeftIdeal {A : Type*} [Ring A] (S : Submonoid A)
    [OreSet S] (I : TwoSidedIdeal A) (h : (mapLeftIdeal S I.asIdeal).IsTwoSided) (w : A[S⁻¹]) :
    w ∈ mapTwoSidedIdeal S I h ↔ w ∈ mapLeftIdeal S I.asIdeal := by
  rw [mem_mapTwoSidedIdeal_iff, mem_mapLeftIdeal_iff]; rfl

private lemma isPrime_ker_of_surjective {A B : Type*} [Ring A] [Ring B] [IsPrimeRing B]
    (φ : A →+* B) (hsurj : Function.Surjective φ) : (TwoSidedIdeal.ker φ).IsPrime := by
  rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
  refine ⟨fun htop ↦ one_ne_zero (α := B) ?_, fun x y hxy ↦ ?_⟩
  · have h1 : (1 : A) ∈ TwoSidedIdeal.ker φ := htop ▸ TwoSidedIdeal.mem_top A
    rw [TwoSidedIdeal.mem_ker, map_one] at h1; exact h1
  · rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker]
    refine (isPrimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›).2 (φ x) (φ y) fun b ↦ ?_
    obtain ⟨r, rfl⟩ := hsurj b
    have hm := hxy r; rwa [TwoSidedIdeal.mem_ker, map_mul, map_mul] at hm

private lemma minimalPrimes_of_prime_pair {A : Type*} [Ring A] [IsSemiprimeRing A]
    {a b : TwoSidedIdeal A} (ha : a.IsPrime) (hb : b.IsPrime)
    (ha_ne : a ≠ ⊥) (hb_ne : b ≠ ⊥) (hinf : a ⊓ b = ⊥) :
    (⊥ : TwoSidedIdeal A).minimalPrimes = {a, b} := by
  have hne : a ≠ b := fun hEq ↦ ha_ne (by rw [← hinf, ← hEq, inf_idem])
  let S : Set (TwoSidedIdeal A) := {a, b}
  symm; refine IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant ?_
    (fun P hP ↦ (Set.mem_insert_iff.mp hP).elim (fun h ↦ h ▸ ha)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hb))
  rw [TwoSidedIdeal.isIrredundant_iff]
  refine ⟨(Set.finite_singleton b).insert a, by rw [sInf_pair, hinf], fun P hP ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hP with hPa | hPb
  · rw [hPa]
    have hd : S \ {a} = {b} := Set.ext fun Q ↦
      ⟨fun ⟨h1, h2⟩ ↦ (Set.mem_insert_iff.mp h1).resolve_left h2,
       fun h ↦ ⟨Or.inr h, fun haQ ↦ hne.symm ((Set.mem_singleton_iff.mp h).symm.trans
         (Set.mem_singleton_iff.mp haQ))⟩⟩
    rw [hd, sInf_singleton]; exact hb_ne
  · rw [Set.mem_singleton_iff.mp hPb]
    have hd : S \ {b} = {a} := Set.ext fun Q ↦
      ⟨fun ⟨h1, h2⟩ ↦ (Set.mem_insert_iff.mp h1).elim id fun hbQ ↦ absurd hbQ h2,
       fun h ↦ ⟨Or.inl (Set.mem_singleton_iff.mp h), fun hbQ ↦ hne
         ((Set.mem_singleton_iff.mp h).symm.trans (Set.mem_singleton_iff.mp hbQ))⟩⟩
    rw [hd, sInf_singleton]; exact ha_ne

/-! ### 1. Counterexample 1: Theorem 3.9 (, un-minimized `(2 → 1)`) -/

section CounterexampleThm39

/-- The countable-dimensional rational Calkin algebra
$C = \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^{(\mathbb{N})}) / F$. -/
abbrev CalkinRatAlg : Type :=
  Module.End ℚ (ℕ →₀ ℚ) ⧸ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)

private lemma exists_notMem_span_fin (f : Module.End ℚ (ℕ →₀ ℚ))
    (hf : f ∉ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) {n : ℕ} (w : Fin n → ℕ →₀ ℚ) :
    ∃ u : ℕ →₀ ℚ, f u ∉ Submodule.span ℚ (Set.range fun i : Fin n ↦ f (w i)) := by
  by_contra hall; push Not at hall
  let W : Submodule ℚ (ℕ →₀ ℚ) := Submodule.span ℚ (Set.range fun i : Fin n ↦ f (w i))
  have hW : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hle : LinearMap.range f ≤ W := by rintro _ ⟨u, rfl⟩; exact hall u
  exact hf (Module.End.mem_finiteRankIdeal_iff.mpr
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)))

private noncomputable def calkinPrefix (f : Module.End ℚ (ℕ →₀ ℚ))
    (hf : f ∉ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) : ∀ n : ℕ, Fin n → ℕ →₀ ℚ
  | 0 => Fin.elim0
  | n + 1 => fun i ↦ if h : i.1 < n then calkinPrefix f hf n ⟨i.1, h⟩
      else Classical.choose (exists_notMem_span_fin f hf (calkinPrefix f hf n))

private lemma exists_left_right_mul_eq_one_of_notMem_finiteRank
    {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∉ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) :
    ∃ g h : Module.End ℚ (ℕ →₀ ℚ), g * f * h = 1 := by
  let v : ℕ → ℕ →₀ ℚ := fun k ↦ calkinPrefix f hf (k + 1) (Fin.last k)
  have hlast : ∀ m : ℕ,
      v m = Classical.choose (exists_notMem_span_fin f hf (calkinPrefix f hf m)) := fun m ↦ by
    dsimp only [v, calkinPrefix, Fin.val_last]
    split_ifs with hm
    · exact absurd hm (lt_irrefl m)
    · rfl
  have hpref : ∀ (n : ℕ) (i : Fin n), calkinPrefix f hf n i = v i.1 := by
    intro n; induction n with
    | zero => intro i; exact i.elim0
    | succ n ih =>
      intro i; dsimp only [calkinPrefix]; split_ifs with hi
      · exact ih ⟨i.1, hi⟩
      · have hil : i = Fin.last n := Fin.ext (by have := i.2; rw [Fin.val_last]; omega)
        rw [hil, Fin.val_last, hlast n]
  have hv_notMem : ∀ m : ℕ,
      f (v m) ∉ Submodule.span ℚ (Set.range fun i : Fin m ↦ f (v i.1)) := fun m ↦ by
    have hspec := Classical.choose_spec (exists_notMem_span_fin f hf (calkinPrefix f hf m))
    have hrng : (fun i : Fin m ↦ f (calkinPrefix f hf m i)) = fun i : Fin m ↦ f (v i.1) :=
      funext fun i ↦ congr_arg f (hpref m i)
    rwa [← hlast m, hrng] at hspec
  let h : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.linearCombination ℚ v
  have hker : LinearMap.ker (f.comp h) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc; by_contra hc0
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum] at hc
    let m := c.support.max' (Finsupp.support_nonempty_iff.mpr hc0)
    have hm_mem : m ∈ c.support := Finset.max'_mem _ _
    have hcm0 : c m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
    rw [← Finset.add_sum_erase _ _ hm_mem, LinearMap.map_smul] at hc
    have hsum_mem : (∑ k ∈ c.support.erase m, f (c k • v k)) ∈
        Submodule.span ℚ (Set.range fun i : Fin m ↦ f (v i.1)) :=
      Submodule.sum_mem _ fun k hk ↦ by
        rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ (c k) (Submodule.subset_span
          ⟨⟨k, lt_of_le_of_ne (Finset.le_max' _ k (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)⟩, rfl⟩)
    have hfvm : f (v m) = -((c m)⁻¹ • ∑ k ∈ c.support.erase m, f (c k • v k)) := by
      rw [← inv_smul_smul₀ hcm0 (f (v m)), eq_neg_of_add_eq_zero_left hc, smul_neg]
    exact hv_notMem m (hfvm ▸ Submodule.neg_mem _ (Submodule.smul_mem _ _ hsum_mem))
  obtain ⟨g, hg⟩ := (f.comp h).exists_leftInverse_of_injective hker
  exact ⟨g, h, (LinearMap.ext fun _ ↦ rfl : (g * f) * h = g.comp (f.comp h)).trans hg⟩

/-- The rational Calkin algebra $C = B / F$ is a simple unital ring (`IsSimpleRing C`). -/
scoped instance instIsSimpleRingCalkinRatAlg : IsSimpleRing CalkinRatAlg := by
  let F := Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)
  let π := TwoSidedIdeal.Quotient.mkRingHom F
  have h1not : (1 : Module.End ℚ (ℕ →₀ ℚ)) ∉ F := fun h1 ↦
    Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat.2.2.2.1
      (by rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one]; exact h1)
  have hNontriv : Nontrivial (TwoSidedIdeal CalkinRatAlg) := ⟨⟨⊥, ⊤, fun hEq ↦ h1not <| by
    have hmk1 : π 1 ∈ (⊥ : TwoSidedIdeal CalkinRatAlg) := hEq ▸ TwoSidedIdeal.mem_top _
    rwa [TwoSidedIdeal.mem_bot, TwoSidedIdeal.Quotient.coe_mkRingHom,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hmk1⟩⟩
  refine ⟨{ toNontrivial := hNontriv, eq_bot_or_eq_top := fun I ↦ ?_ }⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr fun x hx ↦ by rw [TwoSidedIdeal.mem_bot]; exact hall x hx)
    rcases hex with ⟨x, hxI, hx0⟩
    obtain ⟨f, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective F x
    obtain ⟨g, h, hgh⟩ := exists_left_right_mul_eq_one_of_notMem_finiteRank
      (fun hmem ↦ hx0 (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmem))
    have hmk : π g * TwoSidedIdeal.Quotient.mk F f * π h = 1 := by
      rw [← TwoSidedIdeal.Quotient.coe_mkRingHom F, ← map_mul, ← map_mul, hgh, map_one]
    rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal, ← hmk]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)

/-- Over any prime ring $A$, the polynomial ring $A[X]$ is a prime ring. -/
theorem isPrimeRing_polynomial_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A] :
    IsPrimeRing (Polynomial A) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun p q hpq ↦ ?_⟩
  by_contra hne; push Not at hne; rcases hne with ⟨hp0, hq0⟩
  have hlp : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hlq : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hex : ∃ c : A, p.leadingCoeff * c * q.leadingCoeff ≠ 0 := by
    by_contra hall; push Not at hall
    exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›).2
      p.leadingCoeff q.leadingCoeff hall).elim hlp hlq
  rcases hex with ⟨c, hc⟩
  have h0 := congr_arg (fun f : Polynomial A ↦ f.coeff (p.natDegree + q.natDegree))
    (hpq (Polynomial.C c))
  rw [Polynomial.coeff_zero, Polynomial.coeff_mul] at h0
  rw [Finset.sum_eq_single (p.natDegree, q.natDegree)] at h0
  · dsimp only at h0; rw [Polynomial.coeff_mul_C] at h0; exact hc h0
  · intro ij hij hne_ij; rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : p.natDegree < ij.1
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul, zero_mul]
    · have h2 : q.natDegree < ij.2 := by
        have hne1 : ij.1 ≠ p.natDegree := fun he1 ↦ hne_ij (Prod.ext he1 (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
  · exact fun hnotMem ↦ (hnotMem (Finset.mem_antidiagonal.mpr rfl)).elim

/-- `Polynomial CalkinRatAlg` is a prime ring. -/
scoped instance instIsPrimeRingPolynomialCalkinRatAlg : IsPrimeRing (Polynomial CalkinRatAlg) :=
  isPrimeRing_polynomial_of_isPrimeRing CalkinRatAlg

/-- The pullback subring $R = \{(p, b) \in C[x] \times B \mid p(0) = \overline{b}\}$. -/
def calkinPullbackRing : Subring (Polynomial CalkinRatAlg × Module.End ℚ (ℕ →₀ ℚ)) :=
  RingHom.eqLocus
    (Polynomial.constantCoeff.comp (RingHom.fst (Polynomial CalkinRatAlg) (Module.End ℚ (ℕ →₀ ℚ))))
    ((TwoSidedIdeal.Quotient.mkRingHom (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ))).comp
      (RingHom.snd (Polynomial CalkinRatAlg) (Module.End ℚ (ℕ →₀ ℚ))))

@[simp] theorem mem_calkinPullbackRing_iff
    {x : Polynomial CalkinRatAlg × Module.End ℚ (ℕ →₀ ℚ)} :
    x ∈ calkinPullbackRing ↔
      x.1.eval 0 = TwoSidedIdeal.Quotient.mk (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) x.2 := by
  change Polynomial.constantCoeff x.1 = TwoSidedIdeal.Quotient.mkRingHom _ x.2 ↔ _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.constantCoeff_apply,
    TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- First projection $\pi_1 : R \to C[x]$. -/
def calkinPullbackFstHom : calkinPullbackRing →+* Polynomial CalkinRatAlg :=
  (RingHom.fst _ _).comp calkinPullbackRing.subtype
/-- Second projection $\pi_2 : R \to \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}^{(\mathbb{N})})$. -/
def calkinPullbackSndHom : calkinPullbackRing →+* Module.End ℚ (ℕ →₀ ℚ) :=
  (RingHom.snd _ _).comp calkinPullbackRing.subtype
/-- Minimal prime $\mathfrak{p}_1 = \ker \pi_1 = \{0\} \times F$ of `calkinPullbackRing`. -/
def calkinPullbackPrimeFst : TwoSidedIdeal calkinPullbackRing :=
  TwoSidedIdeal.ker calkinPullbackFstHom
/-- Minimal prime $\mathfrak{p}_2 = \ker \pi_2 = x C[x] \times \{0\}$ of `calkinPullbackRing`. -/
def calkinPullbackPrimeSnd : TwoSidedIdeal calkinPullbackRing :=
  TwoSidedIdeal.ker calkinPullbackSndHom

private lemma calkinPullbackFstHom_surjective : Function.Surjective calkinPullbackFstHom := fun p ↦
  let ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective
    (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) (p.eval 0)
  ⟨⟨(p, b), mem_calkinPullbackRing_iff.mpr hb.symm⟩, rfl⟩
private lemma calkinPullbackSndHom_surjective : Function.Surjective calkinPullbackSndHom := fun b ↦
  ⟨⟨(Polynomial.C (TwoSidedIdeal.Quotient.mk
    (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) b), b), by
      rw [mem_calkinPullbackRing_iff, Polynomial.eval_C]⟩, rfl⟩
private lemma calkinPullbackPrimeFst_isPrime : calkinPullbackPrimeFst.IsPrime :=
  isPrime_ker_of_surjective calkinPullbackFstHom calkinPullbackFstHom_surjective
private lemma calkinPullbackPrimeSnd_isPrime : calkinPullbackPrimeSnd.IsPrime :=
  isPrime_ker_of_surjective calkinPullbackSndHom calkinPullbackSndHom_surjective
private lemma calkinPullbackPrime_inf_eq_bot :
    calkinPullbackPrimeFst ⊓ calkinPullbackPrimeSnd = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨⟨p, b⟩, _⟩ ⟨h1, h2⟩; rw [TwoSidedIdeal.mem_bot]
  exact Subtype.ext (Prod.ext h1 h2)

/-- `calkinPullbackRing` is a semiprime ring (`\mathfrak{p}_1 \cap \mathfrak{p}_2 = 0`). -/
scoped instance isSemiprimeRing_calkinPullbackRing : IsSemiprimeRing calkinPullbackRing := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]; intro x hx
  have h1 := (calkinPullbackPrimeFst_isPrime.mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
    rw [hx r]; exact calkinPullbackPrimeFst.zero_mem).elim id id
  have h2 := (calkinPullbackPrimeSnd_isPrime.mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
    rw [hx r]; exact calkinPullbackPrimeSnd.zero_mem).elim id id
  have hbot : x ∈ (⊥ : TwoSidedIdeal calkinPullbackRing) :=
    calkinPullbackPrime_inf_eq_bot ▸ ⟨h1, h2⟩
  rwa [TwoSidedIdeal.mem_bot] at hbot

/-- The minimal primes of `calkinPullbackRing` are precisely
$\{\mathfrak{p}_1, \mathfrak{p}_2\}$. -/
theorem minimalPrimes_calkinPullbackRing :
    (⊥ : TwoSidedIdeal calkinPullbackRing).minimalPrimes =
      {calkinPullbackPrimeFst, calkinPullbackPrimeSnd} := by
  refine minimalPrimes_of_prime_pair calkinPullbackPrimeFst_isPrime calkinPullbackPrimeSnd_isPrime
    (fun hbot ↦ ?_) (fun hbot ↦ ?_) calkinPullbackPrime_inf_eq_bot
  · obtain ⟨f, hfF, hf0⟩ : ∃ f ∈ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ), f ≠ 0 := by
      by_contra hall; push Not at hall
      exact (Module.End.finiteRankIdeal_ne_bot ℚ (ℕ →₀ ℚ))
        (eq_bot_iff.mpr fun f hf ↦ by rw [TwoSidedIdeal.mem_bot]; exact hall f hf)
    have hmemR : ((0 : Polynomial CalkinRatAlg), f) ∈ calkinPullbackRing := by
      rw [mem_calkinPullbackRing_iff, Polynomial.eval_zero,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hfF]
    have hm : (⟨(0, f), hmemR⟩ : calkinPullbackRing) ∈ calkinPullbackPrimeFst := rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hm
    exact hf0 (congr_arg (fun z : calkinPullbackRing ↦ z.1.2) hm)
  · have hmemR : (Polynomial.X, (0 : Module.End ℚ (ℕ →₀ ℚ))) ∈ calkinPullbackRing := by
      rw [mem_calkinPullbackRing_iff, Polynomial.eval_X, map_zero]
    have hm : (⟨(Polynomial.X, 0), hmemR⟩ : calkinPullbackRing) ∈ calkinPullbackPrimeSnd := rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hm
    exact Polynomial.X_ne_zero (congr_arg (fun z : calkinPullbackRing ↦ z.1.1) hm)

/-- Multiplicative submonoid $S_B \subseteq B$ of surjective finite-kernel operators. -/
def fredholmSurjSubmonoid : Submonoid (Module.End ℚ (ℕ →₀ ℚ)) where
  carrier := {s : Module.End ℚ (ℕ →₀ ℚ) |
    Function.Surjective s ∧ Module.Finite ℚ (LinearMap.ker s)}
  one_mem' := ⟨Function.surjective_id, by
    have : Subsingleton ↥(LinearMap.ker (1 : Module.End ℚ (ℕ →₀ ℚ))) :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩
    exact Module.Finite.of_finite⟩
  mul_mem' {s₁ s₂} hs₁ hs₂ := by
    refine ⟨hs₁.1.comp hs₂.1, ?_⟩
    obtain ⟨t₂, ht₂⟩ := s₂.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs₂.1)
    have hF₁ : Module.Finite ℚ (LinearMap.ker s₁) := hs₁.2
    have hF₂ : Module.Finite ℚ (LinearMap.ker s₂) := hs₂.2
    let U : Submodule ℚ (ℕ →₀ ℚ) := Submodule.map t₂ (LinearMap.ker s₁) ⊔ LinearMap.ker s₂
    have hFU : Module.Finite ℚ U :=
      Module.Finite.iff_fg.mpr
        (Submodule.FG.sup ((Module.Finite.iff_fg.mp hF₁).map t₂) (Module.Finite.iff_fg.mp hF₂))
    have hle : LinearMap.ker (s₁.comp s₂) ≤ U := fun v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
      rw [(add_sub_cancel (t₂ (s₂ v)) v).symm]
      refine Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) ?_
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, ht₂, LinearMap.id_apply, sub_self]
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def shiftLeftBy (N : ℕ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lcomapDomain (· + N) (add_left_injective N)

private lemma shiftLeftBy_mem_fredholmSurjSubmonoid (N : ℕ) :
    shiftLeftBy N ∈ fredholmSurjSubmonoid := by
  refine ⟨fun w ↦ ⟨Finsupp.lmapDomain ℚ ℚ (· + N) w, ?_⟩, ?_⟩
  · ext n
    simp only [shiftLeftBy, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective (add_left_injective N)]
  · let W : Submodule ℚ (ℕ →₀ ℚ) :=
      Submodule.span ℚ (Set.range fun i : Fin N ↦ Finsupp.single (i : ℕ) (1 : ℚ))
    have hW : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
    have hle : LinearMap.ker (shiftLeftBy N) ≤ W := fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv
      have hsupp : ∀ m ∈ v.support, m < N := fun m hm ↦ by
        by_contra hge; push Not at hge
        have hv0 : v ((m - N) + N) = 0 := by
          simpa [shiftLeftBy, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply] using
            Finsupp.ext_iff.mp hv (m - N)
        rw [Nat.sub_add_cancel hge] at hv0
        exact (Finsupp.mem_support_iff.mp hm) hv0
      have hv_sum : v = v.sum (fun k a ↦ a • Finsupp.single k (1 : ℚ)) := by
        conv_lhs => rw [← Finsupp.sum_single v]
        exact Finsupp.sum_congr fun k _ ↦ by rw [Finsupp.smul_single', mul_one]
      rw [hv_sum, Finsupp.sum]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hsupp k hk⟩, rfl⟩)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma exists_fredholmSurj_mul_eq_zero_of_mem_finiteRank
    {f : Module.End ℚ (ℕ →₀ ℚ)} (hf : f ∈ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) :
    ∃ s ∈ fredholmSurjSubmonoid, s * f = 0 := by
  obtain ⟨G, hG⟩ := Module.Finite.iff_fg.mp (Module.End.mem_finiteRankIdeal_iff.mp hf)
  let N : ℕ := (G.biUnion Finsupp.support).sup id + 1
  refine ⟨shiftLeftBy N, shiftLeftBy_mem_fredholmSurjSubmonoid N, LinearMap.ext fun v ↦ ?_⟩
  have hle : LinearMap.range f ≤ LinearMap.ker (shiftLeftBy N) := by
    rw [← hG, Submodule.span_le]; intro g hg; rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext n; change g (n + N) = 0; by_contra hgn0
    have hle_sup := Finset.le_sup (f := id)
      (Finset.mem_biUnion.mpr ⟨g, hg, Finsupp.mem_support_iff.mpr hgn0⟩)
    dsimp only [N, id] at hle_sup ⊢; omega
  exact hle (LinearMap.mem_range_self f v)

private lemma exists_calkin_right_inv_of_mem_fredholmSurj
    {s : Module.End ℚ (ℕ →₀ ℚ)} (hs : s ∈ fredholmSurjSubmonoid) :
    ∃ t : Module.End ℚ (ℕ →₀ ℚ),
      s * t = 1 ∧ 1 - t * s ∈ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) := by
  obtain ⟨t, ht⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs.1)
  have hFs : Module.Finite ℚ (LinearMap.ker s) := hs.2
  refine ⟨t, ht, Module.End.mem_finiteRankIdeal_iff.mpr ?_⟩
  have hle : LinearMap.range (1 - t * s) ≤ LinearMap.ker s := by
    rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; change s (v - t (s v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, ht, LinearMap.id_apply, sub_self]
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Multiplicative submonoid $S = \{(C(\overline{s}), s) \mid s \in S_B\} \subseteq R$. -/
def calkinPullbackDenomSet : Submonoid calkinPullbackRing where
  carrier := {r : calkinPullbackRing |
    ∃ s ∈ fredholmSurjSubmonoid,
      r.1 = (Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom
        (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) s), s)}
  one_mem' := ⟨1, fredholmSurjSubmonoid.one_mem, by
    change ((1 : Polynomial CalkinRatAlg), (1 : Module.End ℚ (ℕ →₀ ℚ))) = _
    rw [map_one, Polynomial.C_1]⟩
  mul_mem' {r₁ r₂} hr₁ hr₂ := by
    rcases hr₁ with ⟨s₁, hs₁, he₁⟩; rcases hr₂ with ⟨s₂, hs₂, he₂⟩
    refine ⟨s₁ * s₂, fredholmSurjSubmonoid.mul_mem hs₁ hs₂, ?_⟩
    change (r₁.1.1 * r₂.1.1, r₁.1.2 * r₂.1.2) = _
    rw [congr_arg Prod.fst he₁, congr_arg Prod.fst he₂,
      congr_arg Prod.snd he₁, congr_arg Prod.snd he₂, map_mul, Polynomial.C_mul]

@[simp] theorem mem_calkinPullbackDenomSet_iff {r : calkinPullbackRing} :
    r ∈ calkinPullbackDenomSet ↔
      ∃ s ∈ fredholmSurjSubmonoid,
        r.1 = (Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom
          (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) s), s) := Iff.rfl

private def mkPullbackDenom (s : Module.End ℚ (ℕ →₀ ℚ)) : calkinPullbackRing :=
  ⟨(Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)) s), s),
    by rw [mem_calkinPullbackRing_iff, Polynomial.eval_C, TwoSidedIdeal.Quotient.coe_mkRingHom]⟩

private lemma mkPullbackDenom_mem {s : Module.End ℚ (ℕ →₀ ℚ)} (hs : s ∈ fredholmSurjSubmonoid) :
    mkPullbackDenom s ∈ calkinPullbackDenomSet := ⟨s, hs, rfl⟩

private lemma exists_denom_mul_eq_zero_of_fst_eq_zero {r : calkinPullbackRing} (hr1 : r.1.1 = 0) :
    ∃ t ∈ calkinPullbackDenomSet, t * r = 0 := by
  have hbF : r.1.2 ∈ Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) := by
    have hmk0 := mem_calkinPullbackRing_iff.mp r.2
    rw [hr1, Polynomial.eval_zero] at hmk0
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hmk0.symm
  obtain ⟨u, hu, huf⟩ := exists_fredholmSurj_mul_eq_zero_of_mem_finiteRank hbF
  exact ⟨mkPullbackDenom u, mkPullbackDenom_mem hu,
    Subtype.ext (Prod.ext (by change Polynomial.C _ * r.1.1 = 0; rw [hr1, mul_zero]) huf)⟩

/-- `calkinPullbackDenomSet` is a left denominator set in `calkinPullbackRing`. -/
theorem isLeftDenominatorSet_calkinPullbackDenomSet :
    IsLeftDenominatorSet calkinPullbackDenomSet := by
  let F := Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)
  let π := TwoSidedIdeal.Quotient.mkRingHom F
  rw [isLeftDenominatorSet_iff, isMultiplicativeSet_iff, satisfiesLeftOre_iff]
  refine ⟨fun h0 ↦ ?_, fun r sR ↦ ?_, fun r ⟨⟨sR, hsR'⟩, hrs⟩ ↦ ?_⟩
  · rcases mem_calkinPullbackDenomSet_iff.mp h0 with ⟨s, hs, heq⟩
    have hs0 : s = 0 := (congr_arg Prod.snd heq).symm
    subst hs0; obtain ⟨v, hv⟩ := hs.1 (Finsupp.single 0 1)
    exact Finsupp.single_ne_zero.mpr one_ne_zero hv.symm
  · rcases mem_calkinPullbackDenomSet_iff.mp sR.2 with ⟨s, hs, hsR⟩
    obtain ⟨t, _, htsF⟩ := exists_calkin_right_inv_of_mem_fredholmSurj hs
    have hmk_ts : π t * π s = 1 := by
      have h0 : π (1 - t * s) = 0 := by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr htsF
      rw [map_sub, map_one, map_mul, sub_eq_zero] at h0; exact h0.symm
    let q : Polynomial CalkinRatAlg := r.1.1 * Polynomial.C (π t)
    have hq_mem : (q, r.1.2 * t) ∈ calkinPullbackRing := by
      rw [mem_calkinPullbackRing_iff]
      dsimp only [q]
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_mul_C,
        Polynomial.coeff_zero_eq_eval_zero, mem_calkinPullbackRing_iff.mp r.2,
        ← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul]
    have hdiffF : r.1.2 * t * s - r.1.2 ∈ F := by
      have heq : r.1.2 * t * s - r.1.2 = -(r.1.2 * (1 - t * s)) := by
        rw [mul_sub, mul_one, neg_sub, mul_assoc]
      rw [heq]; exact F.neg_mem (F.mul_mem_left _ _ htsF)
    obtain ⟨u, hu, huf⟩ := exists_fredholmSurj_mul_eq_zero_of_mem_finiteRank hdiffF
    refine ⟨mkPullbackDenom u * ⟨(q, r.1.2 * t), hq_mem⟩,
      ⟨mkPullbackDenom u, mkPullbackDenom_mem hu⟩, (Subtype.ext (Prod.ext ?_ ?_)).symm⟩
    · change (Polynomial.C (π u) * q) * sR.1.1.1 = Polynomial.C (π u) * r.1.1
      rw [congr_arg Prod.fst hsR, mul_assoc, mul_assoc (r.1.1), ← Polynomial.C_mul, hmk_ts,
        Polynomial.C_1, mul_one]
    · change (u * (r.1.2 * t)) * sR.1.1.2 = u * r.1.2
      rw [congr_arg Prod.snd hsR]
      rw [mul_sub, sub_eq_zero] at huf; simpa only [mul_assoc] using huf
  · rcases mem_calkinPullbackDenomSet_iff.mp hsR' with ⟨s, hs, hsR⟩
    obtain ⟨t, hst, _⟩ := exists_calkin_right_inv_of_mem_fredholmSurj hs
    have hmk_st : π s * π t = 1 := by rw [← map_mul, hst, map_one]
    have hp0 : r.1.1 * Polynomial.C (π s) = 0 := by
      have h1 := congr_arg (fun z : calkinPullbackRing ↦ z.1.1) hrs
      rwa [Subring.coe_mul, Prod.fst_mul, congr_arg Prod.fst hsR] at h1
    have hr1 : r.1.1 = 0 := by
      have hm := congr_arg (· * Polynomial.C (π t)) hp0
      rwa [zero_mul, mul_assoc, ← Polynomial.C_mul, hmk_st, Polynomial.C_1, mul_one] at hm
    exact mem_leftTorsionSet_iff_exists_mem.mpr (exists_denom_mul_eq_zero_of_fst_eq_zero hr1)

/-- Canonical `OreSet` instance on `calkinPullbackDenomSet`. -/
scoped instance instOreSetCalkinPullbackDenomSet : OreSet calkinPullbackDenomSet :=
  isLeftDenominatorSet_calkinPullbackDenomSet.oreSet

/-- In `calkinPullbackRing`, $\min(R, S) = \{\mathfrak{p}_1, \mathfrak{p}_2\}$. -/
theorem minDisjoint_calkinPullbackDenomSet :
    minDisjoint calkinPullbackRing calkinPullbackDenomSet =
      {calkinPullbackPrimeFst, calkinPullbackPrimeSnd} := by
  let π := TwoSidedIdeal.Quotient.mkRingHom (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ))
  ext P; rw [mem_minDisjoint_iff, minimalPrimes_calkinPullbackRing]
  refine ⟨fun h ↦ h.1, fun hP ↦ ⟨hP, Set.disjoint_left.mpr fun r hrP hrS ↦ ?_⟩⟩
  rcases mem_calkinPullbackDenomSet_iff.mp hrS with ⟨s, hs, hrs⟩
  rcases hP with rfl | rfl
  · obtain ⟨t, hst, _⟩ := exists_calkin_right_inv_of_mem_fredholmSurj hs
    have hCs : Polynomial.C (π s) = 0 := by
      have h1 : r.1.1 = 0 := hrP; rwa [congr_arg Prod.fst hrs] at h1
    have hmks : π s = 0 := by simpa using congr_arg Polynomial.constantCoeff hCs
    have h10 : (1 : CalkinRatAlg) = 0 := by rw [← map_one π, ← hst, map_mul, hmks, zero_mul]
    exact one_ne_zero h10
  · have hs0 : s = 0 := by have h2 : r.1.2 = 0 := hrP; rwa [congr_arg Prod.snd hrs] at h2
    have hr0 : r = 0 := Subtype.ext (hrs.trans (by rw [hs0, map_zero, Polynomial.C_0]; rfl))
    exact isLeftDenominatorSet_calkinPullbackDenomSet.isLeftOreSet.zero_notMem (hr0 ▸ hrS)

private def calkinDenomUnit (x : calkinPullbackDenomSet) : (Polynomial CalkinRatAlg)ˣ := by
  let s : Module.End ℚ (ℕ →₀ ℚ) := x.1.1.2
  have hs : s ∈ fredholmSurjSubmonoid := by
    rcases mem_calkinPullbackDenomSet_iff.mp x.2 with ⟨s', hs', heq⟩
    rwa [show s = s' from congr_arg Prod.snd heq]
  let t := Classical.choose (exists_calkin_right_inv_of_mem_fredholmSurj hs)
  have hspec := Classical.choose_spec (exists_calkin_right_inv_of_mem_fredholmSurj hs)
  let π := TwoSidedIdeal.Quotient.mkRingHom (Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ))
  refine ⟨Polynomial.C (π s), Polynomial.C (π t),
    by rw [← Polynomial.C_mul, ← map_mul, hspec.1, map_one, Polynomial.C_1], ?_⟩
  have h0 : π (1 - t * s) = 0 := by
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hspec.2
  rw [map_sub, map_one, map_mul, sub_eq_zero] at h0
  rw [← Polynomial.C_mul, ← h0, Polynomial.C_1]

private def calkinDenomUnitsHom : calkinPullbackDenomSet →* (Polynomial CalkinRatAlg)ˣ where
  toFun := calkinDenomUnit
  map_one' := Units.ext <| by
    change Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom _ 1) = 1; rw [map_one, Polynomial.C_1]
  map_mul' x y := Units.ext <| by
    change Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom _ (x.1.1.2 * y.1.1.2)) = _
    rw [map_mul, Polynomial.C_mul]; rfl
private lemma calkinDenomUnitsHom_val (x : calkinPullbackDenomSet) :
    calkinPullbackFstHom x.1 = (calkinDenomUnitsHom x : Polynomial CalkinRatAlg) := by
  rcases mem_calkinPullbackDenomSet_iff.mp x.2 with ⟨s', _, heq⟩
  change x.1.1.1 = Polynomial.C (TwoSidedIdeal.Quotient.mkRingHom _ x.1.1.2)
  rw [congr_arg Prod.fst heq, congr_arg Prod.snd heq]

/-- Canonical ring isomorphism $S^{-1} R \simeq C[x]$. -/
def calkinPullbackLocEquivPolynomial :
    OreLocalization calkinPullbackDenomSet calkinPullbackRing ≃+* Polynomial CalkinRatAlg :=
  RingEquiv.ofBijective (OreLocalization.universalHom calkinPullbackFstHom calkinDenomUnitsHom
      calkinDenomUnitsHom_val) <| by
    let Φ := OreLocalization.universalHom calkinPullbackFstHom calkinDenomUnitsHom
      calkinDenomUnitsHom_val
    refine ⟨?_, fun p ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]; intro w hw
      induction w using OreLocalization.ind with
      | _ r s =>
        rw [OreLocalization.universalHom_apply] at hw
        have hr1 : r.1.1 = 0 := by
          have hm := congr_arg ((calkinDenomUnitsHom s : Polynomial CalkinRatAlg) * ·) hw
          rwa [mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at hm
        obtain ⟨t, ht, htr⟩ := exists_denom_mul_eq_zero_of_fst_eq_zero hr1
        rw [OreLocalization.expand' r s ⟨t, ht⟩, Submonoid.smul_def, smul_eq_mul, htr,
          OreLocalization.zero_oreDiv]
    · obtain ⟨r, hr⟩ := calkinPullbackFstHom_surjective p
      refine ⟨r /ₒ 1, ?_⟩; change Φ (r /ₒ 1) = p
      rw [OreLocalization.universalHom_apply, map_one, inv_one, Units.val_one, one_mul, hr]

private lemma mapLeftIdeal_calkinPullback_eq_comap (I : TwoSidedIdeal calkinPullbackRing)
    (J : TwoSidedIdeal (Polynomial CalkinRatAlg))
    (hforw : ∀ r ∈ I, calkinPullbackFstHom r ∈ J)
    (hback : ∀ q ∈ J, ∃ r ∈ I, calkinPullbackFstHom r = q) :
    mapLeftIdeal calkinPullbackDenomSet I.asIdeal =
      J.asIdeal.comap calkinPullbackLocEquivPolynomial.toRingHom := by
  let e := calkinPullbackLocEquivPolynomial
  have he_app : ∀ (r : calkinPullbackRing) (s : calkinPullbackDenomSet),
      e (r /ₒ s) = ↑(calkinDenomUnitsHom s)⁻¹ * calkinPullbackFstHom r := fun r s ↦
    OreLocalization.universalHom_apply calkinPullbackFstHom calkinDenomUnitsHom
      calkinDenomUnitsHom_val
  ext w; rw [mem_mapLeftIdeal_iff, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨a, s, ha, rfl⟩
    change e (a /ₒ s) ∈ J; rw [he_app]; exact J.mul_mem_left _ _ (hforw a ha)
  · obtain ⟨r, hrI, hrq⟩ := hback (e w) hw
    refine ⟨r, 1, hrI, e.injective ?_⟩
    rw [he_app, map_one, inv_one, Units.val_one, one_mul]; exact hrq.symm

/-- Counterexample for  (`(2 → 1)`, `README.md` Formalization Notes Item 1):
`calkinPullbackRing` is semiprime with $|\min(R)| < \infty$, `calkinPullbackDenomSet` is a left
denominator set, and every $\mathfrak{p} \in \min(R, S)$ extends to a two-sided prime ideal of
$S^{-1}R$, yet $\min(S^{-1}R) \neq \{S^{-1}\mathfrak{p} \mid \mathfrak{p} \in \min(R, S)\}$. -/
theorem disproof_thm_3_9_two_imp_one_unminimized :
    IsSemiprimeRing calkinPullbackRing ∧
      (⊥ : TwoSidedIdeal calkinPullbackRing).minimalPrimes.Finite ∧
      IsLeftDenominatorSet calkinPullbackDenomSet ∧
      (∃ hTwo : ∀ P ∈ minDisjoint calkinPullbackRing calkinPullbackDenomSet,
          (mapLeftIdeal calkinPullbackDenomSet P.asIdeal).IsTwoSided,
        (∀ P (hP : P ∈ minDisjoint calkinPullbackRing calkinPullbackDenomSet),
          (mapTwoSidedIdeal calkinPullbackDenomSet P (hTwo P hP)).IsPrime) ∧
        (⊥ : TwoSidedIdeal
            (OreLocalization calkinPullbackDenomSet calkinPullbackRing)).minimalPrimes ≠
          {Q | ∃ (P : TwoSidedIdeal calkinPullbackRing)
            (hP : P ∈ minDisjoint calkinPullbackRing calkinPullbackDenomSet),
            Q = mapTwoSidedIdeal calkinPullbackDenomSet P (hTwo P hP)}) := by
  let e := calkinPullbackLocEquivPolynomial
  let J_X : TwoSidedIdeal (Polynomial CalkinRatAlg) :=
    TwoSidedIdeal.ker Polynomial.constantCoeff
  have hmap1 : mapLeftIdeal calkinPullbackDenomSet calkinPullbackPrimeFst.asIdeal =
      (⊥ : TwoSidedIdeal (Polynomial CalkinRatAlg)).asIdeal.comap e.toRingHom :=
    mapLeftIdeal_calkinPullback_eq_comap calkinPullbackPrimeFst ⊥
      (fun r hr ↦ by rw [TwoSidedIdeal.mem_bot]; exact hr)
      (fun q hq ↦ ⟨0, calkinPullbackPrimeFst.zero_mem, by
        rw [TwoSidedIdeal.mem_bot] at hq; rw [hq, map_zero]⟩)
  have hmap2 : mapLeftIdeal calkinPullbackDenomSet calkinPullbackPrimeSnd.asIdeal =
      J_X.asIdeal.comap e.toRingHom :=
    mapLeftIdeal_calkinPullback_eq_comap calkinPullbackPrimeSnd J_X
      (fun r hr ↦ by
        rw [TwoSidedIdeal.mem_ker, Polynomial.constantCoeff_apply,
          Polynomial.coeff_zero_eq_eval_zero]
        change (r.1.1).eval 0 = 0
        have hr0 : r.1.2 = 0 := hr; rw [mem_calkinPullbackRing_iff.mp r.2, hr0, map_zero])
      (fun q hq ↦ by
        have hq0 : q.eval 0 = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_apply]; exact hq
        exact ⟨⟨(q, 0), by rw [mem_calkinPullbackRing_iff, hq0, map_zero]⟩, rfl, rfl⟩)
  have hTwo : ∀ P ∈ minDisjoint calkinPullbackRing calkinPullbackDenomSet,
      (mapLeftIdeal calkinPullbackDenomSet P.asIdeal).IsTwoSided := fun P hP ↦ by
    rw [minDisjoint_calkinPullbackDenomSet] at hP
    rcases hP with rfl | rfl <;> [rw [hmap1]; rw [hmap2]] <;> infer_instance
  have hFinR : (⊥ : TwoSidedIdeal calkinPullbackRing).minimalPrimes.Finite := by
    rw [minimalPrimes_calkinPullbackRing]; exact (Set.finite_singleton _).insert _
  refine ⟨inferInstance, hFinR, isLeftDenominatorSet_calkinPullbackDenomSet,
    ⟨hTwo, fun P hP ↦ ?_, fun hEq ↦ ?_⟩⟩
  · have hP' := hP; rw [minDisjoint_calkinPullbackDenomSet] at hP'
    rcases hP' with rfl | rfl
    · have hEq1 : mapTwoSidedIdeal calkinPullbackDenomSet calkinPullbackPrimeFst
          (hTwo _ hP) = TwoSidedIdeal.ker e.toRingHom := by
        ext w
        rw [mem_mapTwoSidedIdeal_iff_mapLeftIdeal, hmap1, Ideal.mem_comap, TwoSidedIdeal.mem_ker,
          RingEquiv.toRingHom_eq_coe, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_bot]
      rw [hEq1]; exact isPrime_ker_of_surjective e.toRingHom e.surjective
    · have hEq2 : mapTwoSidedIdeal calkinPullbackDenomSet calkinPullbackPrimeSnd
          (hTwo _ hP) = TwoSidedIdeal.ker (Polynomial.constantCoeff.comp e.toRingHom) := by
        ext w
        rw [mem_mapTwoSidedIdeal_iff_mapLeftIdeal, hmap2, Ideal.mem_comap, TwoSidedIdeal.mem_ker,
          TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
          RingEquiv.toRingHom_eq_coe]
      rw [hEq2]
      have hsurjC : Function.Surjective
          (Polynomial.constantCoeff (R := CalkinRatAlg)) := fun c ↦
        ⟨Polynomial.C c, by rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]⟩
      exact isPrime_ker_of_surjective _ (hsurjC.comp e.surjective)
  · have hPrimeLoc : IsPrimeRing (OreLocalization calkinPullbackDenomSet calkinPullbackRing) := by
      rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
      refine ⟨⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := Polynomial CalkinRatAlg)
        (by rw [← map_one e, h10, map_zero])⟩⟩, fun a b hab ↦ ?_⟩
      rcases (isPrimeRing_iff_forall_mul_mul_eq_zero.mp
        instIsPrimeRingPolynomialCalkinRatAlg).2 (e a) (e b) (fun p ↦ by
          obtain ⟨r, rfl⟩ := e.surjective p
          rw [← map_mul, ← map_mul, hab r, map_zero]) with ha | hb
      · exact Or.inl (e.injective (ha.trans (map_zero e).symm))
      · exact Or.inr (e.injective (hb.trans (map_zero e).symm))
    have hminLoc : (⊥ : TwoSidedIdeal
        (OreLocalization calkinPullbackDenomSet calkinPullbackRing)).minimalPrimes = {⊥} :=
      @TwoSidedIdeal.minimalPrimes_bot_eq_singleton_of_isPrimeRing _ _ hPrimeLoc
    have hP2_mem : calkinPullbackPrimeSnd ∈
        minDisjoint calkinPullbackRing calkinPullbackDenomSet := by
      rw [minDisjoint_calkinPullbackDenomSet]; exact Or.inr rfl
    let Q₂ := mapTwoSidedIdeal calkinPullbackDenomSet calkinPullbackPrimeSnd
      (hTwo calkinPullbackPrimeSnd hP2_mem)
    have hQ2_in : Q₂ ∈ (⊥ : TwoSidedIdeal _).minimalPrimes := by
      rw [hEq]; exact ⟨calkinPullbackPrimeSnd, hP2_mem, rfl⟩
    rw [hminLoc, Set.mem_singleton_iff] at hQ2_in
    obtain ⟨wX, hwX⟩ := e.surjective Polynomial.X
    have hwX_mem : wX ∈ Q₂ := by
      rw [mem_mapTwoSidedIdeal_iff_mapLeftIdeal, hmap2, Ideal.mem_comap,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hwX, TwoSidedIdeal.mem_asIdeal,
        TwoSidedIdeal.mem_ker, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero]
    rw [hQ2_in, TwoSidedIdeal.mem_bot] at hwX_mem
    rw [hwX_mem, map_zero] at hwX; exact Polynomial.X_ne_zero hwX.symm
end CounterexampleThm39

/-! ### 2. Counterexample 2: Equation (10) (, `main.tex:2745-2751`) -/

section CounterexampleEqRqqkZ1

/-- Counterexample for  (`main.tex:2745-2751`, `README.md` Formalization Notes
Item 2): on $R = \mathbb{Q} \times \mathbb{Q}$, there exist $\mathfrak{q} \in \mathrm{Spec}(Z(R))$
and $\mathfrak{p} \in \mathrm{Spec}(R)$ with $\mathfrak{p} \cap Z(R) \not\subseteq \mathfrak{q}$
such that $\mathfrak{p}_\mathfrak{q} = R_\mathfrak{q} = \top$ is not a prime ideal of
$R_\mathfrak{q}$ and $R_\mathfrak{q} / \mathfrak{p}_\mathfrak{q}$ is not a prime ring. -/
theorem disproof_eq_RqqkZ_1_unrestricted_prime_localization :
    ∃ (q : PrimeSpectrum (Subring.center (ℚ × ℚ)))
      (P : TwoSidedIdeal.PrimeSpectrum (ℚ × ℚ)),
      ¬ restrictToCenter P.asTwoSidedIdeal ≤ q.asIdeal ∧
        localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal = ⊤ ∧
        ¬ (localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal).IsPrime ∧
        ¬ IsPrimeRing
          (CenterPrimeLocalization (ℚ × ℚ) q.asIdeal ⧸
            localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal) := by
  let p₁ : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.ker (RingHom.fst ℚ ℚ)
  let p₂ : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.ker (RingHom.snd ℚ ℚ)
  have hp₁ : p₁.IsPrime := isPrime_ker_of_surjective (RingHom.fst ℚ ℚ) (fun a ↦ ⟨(a, 0), rfl⟩)
  have hp₂ : p₂.IsPrime := isPrime_ker_of_surjective (RingHom.snd ℚ ℚ) (fun b ↦ ⟨(0, b), rfl⟩)
  let q : PrimeSpectrum (Subring.center (ℚ × ℚ)) := centerRestrict (ℚ × ℚ) ⟨p₁, hp₁⟩
  let P : TwoSidedIdeal.PrimeSpectrum (ℚ × ℚ) := ⟨p₂, hp₂⟩
  let e₁ : Subring.center (ℚ × ℚ) :=
    ⟨((1 : ℚ), (0 : ℚ)), Subring.mem_center_iff.mpr fun r ↦ mul_comm r _⟩
  have he₁_not : e₁ ∉ q.asIdeal := fun hm ↦
    one_ne_zero (mem_restrictToCenter_iff.mp
      (centerRestrict_asIdeal (R := ℚ × ℚ) ⟨p₁, hp₁⟩ ▸ hm))
  have he₁_P : e₁ ∈ restrictToCenter P.asTwoSidedIdeal :=
    mem_restrictToCenter_iff.mpr (rfl : ((1 : ℚ), (0 : ℚ)) ∈ p₂)
  have hnot_le : ¬ restrictToCenter P.asTwoSidedIdeal ≤ q.asIdeal :=
    fun hle ↦ he₁_not (hle he₁_P)
  have hloc_top : localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal = ⊤ := by
    let s₁ : centerPrimeComplSubmonoid q.asIdeal :=
      ⟨e₁.1, mem_centerPrimeComplSubmonoid_iff.mpr ⟨e₁, he₁_not, rfl⟩⟩
    rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
    have hs₁_p₂ : s₁.1 ∈ P.asTwoSidedIdeal := rfl
    have h1 : s₁.1 /ₒ s₁ = (1 : CenterPrimeLocalization (ℚ × ℚ) q.asIdeal) :=
      OreLocalization.div_eq_one' s₁.2
    rw [← h1]
    exact (mem_localizeAtCenterPrime_iff (q := q.asIdeal) (I := P.asTwoSidedIdeal)).mpr
      ⟨s₁.1, s₁, hs₁_p₂, rfl⟩
  refine ⟨q, P, hnot_le, hloc_top, fun hpr ↦ hpr.ne_top hloc_top, fun hprRing ↦ ?_⟩
  let Q := CenterPrimeLocalization (ℚ × ℚ) q.asIdeal ⧸
    localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal
  have _ : Nontrivial Q := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hprRing).1
  have h10 : (1 : Q) = 0 := by
    rw [← map_one (TwoSidedIdeal.Quotient.mkRingHom
      (localizeAtCenterPrime q.asIdeal P.asTwoSidedIdeal)),
      TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem, hloc_top]
    exact TwoSidedIdeal.mem_top _
  exact one_ne_zero h10

end CounterexampleEqRqqkZ1

/-! ### 3. Counterexample 3: Proposition 5.1(3) -/

section CounterexampleProp51
/-- Counterexample for (3) (`README.md` Formalization Notes Item 3): on
$R = \mathbb{Z}$, the prime $\mathfrak{q} = (2) \in \mathrm{Spec}(Z(\mathbb{Z}))$ lies in
$\mathrm{im}(\rho_{\mathbb{Z}})$, yet no minimal prime $\mathfrak{p} \in \min(\mathbb{Z}) = \{0\}$
restricts to $\mathfrak{q}$. -/
theorem disproof_prop_5_1_3_unconditional :
    ∃ q : PrimeSpectrum (Subring.center ℤ),
      q ∈ Set.range (centerRestrict ℤ) ∧
        ¬ ∃ P ∈ (⊥ : TwoSidedIdeal ℤ).minimalPrimes, restrictToCenter P = q.asIdeal := by
  have h2prime : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop; rcases htop with ⟨c, hc⟩; omega
    · rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      rw [Ideal.mem_span_singleton] at hab; rcases hab with ⟨c, hc⟩
      by_cases ha : a % 2 = 0
      · exact Or.inl ⟨a / 2, by omega⟩
      · have hm := congr_arg (· % 2) hc
        have ha1 : a % 2 = 1 := by omega
        rw [Int.mul_emod, ha1, one_mul, Int.emod_emod, Int.mul_emod_right] at hm
        exact Or.inr ⟨b / 2, by omega⟩
  let P₂ : TwoSidedIdeal ℤ := (Ideal.span {(2 : ℤ)}).toTwoSided
  have hP₂ : P₂.IsPrime := by
    rw [TwoSidedIdeal.isPrime_iff_asIdeal_isPrime]; simpa [P₂] using h2prime
  let q : PrimeSpectrum (Subring.center ℤ) := centerRestrict ℤ ⟨P₂, hP₂⟩
  refine ⟨q, ⟨⟨P₂, hP₂⟩, rfl⟩, fun ⟨P, hP, hEq⟩ ↦ ?_⟩
  rw [TwoSidedIdeal.minimalPrimes_bot_int, Set.mem_singleton_iff] at hP; subst hP
  let z₂ : Subring.center ℤ := ⟨2, Subring.mem_center_iff.mpr fun r ↦ mul_comm r 2⟩
  have hz₂_q : z₂ ∈ q.asIdeal := by
    rw [centerRestrict_asIdeal, mem_restrictToCenter_iff]
    exact Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)
  rw [← hEq, mem_restrictToCenter_iff, TwoSidedIdeal.mem_bot] at hz₂_q
  exact (by decide : (2 : ℤ) ≠ 0) hz₂_q
end CounterexampleProp51

/-! ### 4. Counterexample 4: Lemma 5.2(4, 5) (, finite $n \ge 1$) -/

section CounterexampleLemma52
/-- Counterexample for (4, 5) for finite $n \ge 1$ (`README.md` Formalization
Notes Item 4): for every field $K$ and finite $n \ge 1$, $Z(A_n) \neq P_n$, and
$\mathfrak{p}_{\{0\}} \cap Z(A_n)$ contains an element outside $P_n$ (hence outside the ideal of
$P_n$ generated by $\{z_j \mid j \neq 0\}$). -/
theorem disproof_lemma_5_2_4_5_finite (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    Subring.center (bavulaCenterCounterexampleAlg K (Fin n)) ≠
      (bavulaIncludeRightHom K (Fin n)).range ∧
    ∃ z : Subring.center (bavulaCenterCounterexampleAlg K (Fin n)),
      z ∈ restrictToCenter (bavulaMinimalPrime K ({0} : Set (Fin n))) ∧
        (z : bavulaCenterCounterexampleAlg K (Fin n)) ∉
          (bavulaIncludeRightHom K (Fin n)).range := by
  refine ⟨fun hEq ↦ bavulaFiniteCenterWitness_notMem_range_includeRight K n
    (hEq ▸ bavulaFiniteCenterWitness_mem_center K n), ?_⟩
  refine ⟨⟨bavulaFiniteCenterWitness K n, bavulaFiniteCenterWitness_mem_center K n⟩, ?_,
    bavulaFiniteCenterWitness_notMem_range_includeRight K n⟩
  rw [mem_restrictToCenter_iff, Subtype.coe_mk, bavulaFiniteCenterWitness_def]
  refine (bavulaMinimalPrime K ({0} : Set (Fin n))).mul_mem_right _ _ ?_
  change bavulaGenX K (Fin n) (Fin n) id 0 ∈
    bavulaGenMinimalPrime K (Fin n) (Fin n) id ({0} : Set (Fin n))
  rw [bavulaGenMinimalPrime_def]; exact TwoSidedIdeal.subset_span (Or.inl ⟨0, rfl, rfl⟩)
end CounterexampleLemma52

/-! ### 5. Counterexample 5: Corollary 5.5(3) -/

section CounterexampleCor55

private instance instIsSemiprimeRingRatProd : IsSemiprimeRing (ℚ × ℚ) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]; intro x hx
  have h1 := hx 1; rw [mul_one] at h1
  exact Prod.ext (mul_self_eq_zero.mp (congr_arg Prod.fst h1))
    (mul_self_eq_zero.mp (congr_arg Prod.snd h1))

/-- Counterexample for (3) (`README.md` Formalization Notes Item 5):
$R = \mathbb{Q} \times \mathbb{Q}$ satisfies all hypotheses of  (semiprime,
$|\min(R)| < \infty$, $|\min(Z(R))| < \infty$, $\mathcal{C}_{Z(R)} \subseteq \mathcal{C}_R$), yet
for $\mathfrak{q}_1 = 0 \times \mathbb{Q} \in \min(Z(R))$ and
$\mathfrak{p}_2 = \mathbb{Q} \times 0 \in \min(R)$, $(\mathfrak{p}_2)_{\mathfrak{q}_1} =
R_{\mathfrak{q}_1} \notin \min(R_{\mathfrak{q}_1})$. -/
theorem disproof_cor_5_5_3_unrestricted_minimalPrimes :
    IsSemiprimeRing (ℚ × ℚ) ∧
      (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes.Finite ∧
      (minimalPrimes (Subring.center (ℚ × ℚ))).Finite ∧
      centerRegularImage (ℚ × ℚ) ≤ (ℚ × ℚ)⁰ ∧
      ∃ (q : minimalPrimes (Subring.center (ℚ × ℚ)))
        (P : TwoSidedIdeal (ℚ × ℚ)),
        P ∈ (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes ∧
          localizeAtCenterPrime q.1 P = ⊤ ∧
          localizeAtCenterPrime q.1 P ∉
            (⊥ : TwoSidedIdeal (CenterPrimeLocalization (ℚ × ℚ) q.1)).minimalPrimes := by
  let p₁ : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.ker (RingHom.fst ℚ ℚ)
  let p₂ : TwoSidedIdeal (ℚ × ℚ) := TwoSidedIdeal.ker (RingHom.snd ℚ ℚ)
  have hp₁ : p₁.IsPrime := isPrime_ker_of_surjective (RingHom.fst ℚ ℚ) (fun a ↦ ⟨(a, 0), rfl⟩)
  have hp₂ : p₂.IsPrime := isPrime_ker_of_surjective (RingHom.snd ℚ ℚ) (fun b ↦ ⟨(0, b), rfl⟩)
  have hp1_ne : p₁ ≠ ⊥ := fun hbot ↦ by
    have hm : ((0 : ℚ), (1 : ℚ)) ∈ p₁ := rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hm; exact one_ne_zero (congr_arg Prod.snd hm)
  have hp2_ne : p₂ ≠ ⊥ := fun hbot ↦ by
    have hm : ((1 : ℚ), (0 : ℚ)) ∈ p₂ := rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hm; exact one_ne_zero (congr_arg Prod.fst hm)
  have hp_inf : p₁ ⊓ p₂ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨h1, h2⟩; rw [TwoSidedIdeal.mem_bot]; exact Prod.ext h1 h2
  have hminR : (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes = {p₁, p₂} :=
    minimalPrimes_of_prime_pair hp₁ hp₂ hp1_ne hp2_ne hp_inf
  have hFinR : (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes.Finite := by
    rw [hminR]; exact (Set.finite_singleton p₂).insert p₁
  have hFinZ : (minimalPrimes (Subring.center (ℚ × ℚ))).Finite := minimalPrimes_center_finite hFinR
  have hC : centerRegularImage (ℚ × ℚ) ≤ (ℚ × ℚ)⁰ := fun c hc ↦ by
    rcases mem_centerRegularImage_iff.mp hc with ⟨z, hz, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hzx ↦ ?_, fun x hxz ↦ ?_⟩
    · let xZ : Subring.center (ℚ × ℚ) := ⟨x, Subring.mem_center_iff.mpr fun r ↦ mul_comm r x⟩
      exact congr_arg Subtype.val ((mem_nonZeroDivisors_iff.mp hz).1 xZ (Subtype.ext hzx))
    · let xZ : Subring.center (ℚ × ℚ) := ⟨x, Subring.mem_center_iff.mpr fun r ↦ mul_comm r x⟩
      exact congr_arg Subtype.val ((mem_nonZeroDivisors_iff.mp hz).2 xZ (Subtype.ext hxz))
  have hmin_map : ∀ P ∈ (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes,
      restrictToCenter P ∈ minimalPrimes (Subring.center (ℚ × ℚ)) :=
    ((centerRegularImage_le_nonZeroDivisors_tfae hFinR).out 1 3).mp hC
  have hp1_min : p₁ ∈ (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes := by rw [hminR]; exact Or.inl rfl
  have hp2_min : p₂ ∈ (⊥ : TwoSidedIdeal (ℚ × ℚ)).minimalPrimes := by rw [hminR]; exact Or.inr rfl
  let q₁ : minimalPrimes (Subring.center (ℚ × ℚ)) := ⟨restrictToCenter p₁, hmin_map p₁ hp1_min⟩
  have hloc_top : localizeAtCenterPrime q₁.1 p₂ = ⊤ := by
    let e₁ : Subring.center (ℚ × ℚ) :=
      ⟨((1 : ℚ), (0 : ℚ)), Subring.mem_center_iff.mpr fun r ↦ mul_comm r _⟩
    have he₁_not : e₁ ∉ q₁.1 := fun hm ↦ one_ne_zero (mem_restrictToCenter_iff.mp hm)
    let s₁ : centerPrimeComplSubmonoid q₁.1 :=
      ⟨e₁.1, mem_centerPrimeComplSubmonoid_iff.mpr ⟨e₁, he₁_not, rfl⟩⟩
    rw [← TwoSidedIdeal.asIdeal_eq_top_iff, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
    have hs₁_p₂ : s₁.1 ∈ p₂ := rfl
    have h1 : s₁.1 /ₒ s₁ = (1 : CenterPrimeLocalization (ℚ × ℚ) q₁.1) :=
      OreLocalization.div_eq_one' s₁.2
    rw [← h1]
    exact (mem_localizeAtCenterPrime_iff (q := q₁.1) (I := p₂)).mpr ⟨s₁.1, s₁, hs₁_p₂, rfl⟩
  refine ⟨inferInstance, hFinR, hFinZ, hC, q₁, p₂, hp2_min, hloc_top, fun hminL ↦ ?_⟩
  exact (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hminL).ne_top hloc_top

end CounterexampleCor55

end Papers.arxiv_2312_17299
