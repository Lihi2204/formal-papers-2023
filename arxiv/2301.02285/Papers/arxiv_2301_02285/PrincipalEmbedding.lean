module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Polstra, "Primary Decompositions of
   Regular Sequences", arXiv:2301.02285v1, https://arxiv.org/abs/2301.02285v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import Papers.arxiv_2301_02285.RegularSequenceColon

/-!
# Primary Kernels into Injective Hulls and Swanson's Theorem for a Regular Element (`t = 1`)

This module formalizes the `P`-primary kernel lemma (`Main.tex:253-260`) and the valid `t = 1`
(single regular element) case of Theorem 2.2 (, `Main.tex:206-236`) and Corollary 2.3 / Theorem 1.1
(, `Main.tex:118-125, 238-261`) of
Thomas Polstra, *Primary Decompositions of Regular Sequences* (`arXiv:2301.02285v1`):

1. **`P`-primary kernels of maps into injective hulls (`Main.tex:253-260`)**:
   - If `Q` is a `P`-primary ideal of a commutative ring `R`, `ι : (R ⧸ Q) →ₗ[R] E` is an
     injective envelope of `R ⧸ Q` (in particular, `Q = P` for `P ∈ Spec(R)` and `E = E_R(R ⧸ P)`),
     and `f : R →ₗ[R] E` is a nonzero `R`-linear map annihilated by `P ^ m`, then the kernel ideal
     `LinearMap.ker f` is `P`-primary (`Ideal.IsPPrimary`) and contains `P ^ m`.
2. **Theorem 2.2 for a single regular element (`t = 1`, `Main.tex:206-236`)**:
   - When `t = 1` (`x : R` a regular element), the lift `ψ₀ : R →ₗ[R] E i` produced by Sharp's
     Lemma (`sharps_lemma_of_isSMulRegular`) satisfies `x • ψ₀ = φ_m` and therefore automatically
     vanishes on `(x^{n+1})`, descending to `R ⧸ Ideal.span {x^{n+1}}`. Induction on `n ≥ 1`
     produces the embedding `φ_n : R ⧸ Ideal.span {x ^ n} →ₗ[R] Fin m → ∀ i, E i` annihilated
     componentwise by `Λ i ^ (C * n)`.
3. **Swanson's Theorem for a single regular element (`t = 1`, `Main.tex:118-125, 238-261`)**:
   - Combining a primary decomposition of `(x)` with
     `embedding_regular_element_into_injective_modules` and
     `isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary` yields a finite set of prime ideals
     `Λ` and a constant `C ≥ 1` such that for every `n ≥ 1`, `(x ^ n)` admits a primary
     decomposition into primary ideals `Q` with `Q.radical ∈ Λ` and `Q.radical ^ (C * n) ≤ Q`.

## Main declarations

* `Papers.arxiv_2301_02285.isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary`,
  `Papers.arxiv_2301_02285.isPPrimary_ker_of_to_injectiveEnvelope`: `P`-primary kernel into an
  injective hull (`Main.tex:253-260`).
* `Papers.arxiv_2301_02285.embedding_regular_element_into_injective_modules`: Theorem 2.2 for a
  single regular element (`t = 1`, `Main.tex:206-236`).
* `Papers.arxiv_2301_02285.swanson_theorem_for_regular_element`: Corollary 2.3 / Theorem 1.1 for a
  single regular element (`t = 1`, `Main.tex:118-125, 238-261`).

## Source correspondence

* `Main.tex` (`arXiv:2301.02285v1`):
  - Primary kernel deduction (`Main.tex:253-260`):
    `isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary`,
    `isPPrimary_ker_of_to_injectiveEnvelope`.
  - Theorem 2.2 (,
    `Main.tex:206-236`, `t = 1` case): `embedding_regular_element_into_injective_modules`.
  - Corollary 2.3 (,
    `Main.tex:238-261`) and Theorem 1.1 (, `Main.tex:118-125`, `t = 1`
    case): `swanson_theorem_for_regular_element`.

## Formalization Notes

* For `t ≥ 2`, Theorem 2.2 (,
  `Main.tex:206-217`) is refuted in `Papers.arxiv_2301_02285.Refutation`. For `t = 1` (Sharp's
  principal regular ideal case), the argument in `Main.tex:219-261` is sound and is formalized here.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_02285

open Ideal Submodule

universe u v

variable {R : Type u} [CommRing R]

/-- **Primary kernel into an injective hull of a `P`-primary quotient (`Main.tex:253-260`).**
Let `Q` be a `P`-primary ideal of a commutative ring `R`, `ι : (R ⧸ Q) →ₗ[R] E` an injective
envelope of `R ⧸ Q`, and `f : R →ₗ[R] E` a nonzero `R`-linear map such that `P ^ m` annihilates
`f`. Then `LinearMap.ker f` is a `P`-primary ideal of `R`
(`Ideal.IsPPrimary (LinearMap.ker f : Ideal R) P`) and `P ^ m ≤ LinearMap.ker f`. -/
theorem isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary
    {Q P : Ideal R} (hQ : Q.IsPPrimary P) {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ Q) →ₗ[R] E} (hE : TauCeti.IsInjectiveEnvelope ι)
    {f : R →ₗ[R] E} (hf_ne : f ≠ 0) {m : ℕ} (hfm : IdealAnnihilatesMap (P ^ m) f) :
    Ideal.IsPPrimary (LinearMap.ker f : Ideal R) P ∧ P ^ m ≤ LinearMap.ker f := by
  let K : Ideal R := LinearMap.ker f
  have hP : P.IsPrime := hQ.isPrime
  have hle : P ^ m ≤ K := idealAnnihilatesMap_ring_iff_le_ker.mp hfm
  refine ⟨?_, hle⟩
  have hne_top : K ≠ ⊤ := by
    intro htop
    apply hf_ne
    apply LinearMap.ext_ring
    have h1 : (1 : R) ∈ K := htop.symm ▸ Submodule.mem_top
    simpa [K] using h1
  have hprim : ∀ {a b : R}, a * b ∈ K → a ∈ K ∨ b ∈ P := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    obtain ⟨ha, hb⟩ := hnot
    change f a ≠ 0 at ha
    change f (a * b) = 0 at hab
    obtain ⟨r, ⟨q, hιq⟩, hr_ne⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hE.isEssential_range (f a) ha
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hu_not_mem : u ∉ Q := by
      intro huQ
      apply hr_ne
      rw [← hιq, Ideal.Quotient.eq_zero_iff_mem.mpr huQ, map_zero]
    have hbu_not_mem : u * b ∉ Q := fun hub ↦ (hQ.mem_or_mem hub).elim hu_not_mem hb
    have hbu_zero : Ideal.Quotient.mk Q (u * b) = 0 := by
      apply hE.injective
      have hmk : Ideal.Quotient.mk Q (u * b) = b • Ideal.Quotient.mk Q u := by
        change Ideal.Quotient.mk Q (u * b) = Ideal.Quotient.mk Q (b * u)
        rw [mul_comm]
      rw [map_zero, hmk, map_smul, hιq, smul_comm, ← map_smul, smul_eq_mul, mul_comm b a, hab,
        smul_zero]
    exact hbu_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hbu_zero)
  have hrad_le : K.radical ≤ P := by
    intro x hx
    obtain ⟨k, hxk⟩ := hx
    have h1 : (1 : R) ∉ K := fun h1 ↦ hne_top ((Ideal.eq_top_iff_one K).mpr h1)
    have hxk' : (1 : R) * x ^ k ∈ K := by simpa using hxk
    exact hP.mem_of_pow_mem k ((hprim hxk').resolve_left h1)
  have hP_le_rad : P ≤ K.radical := by
    intro x hx
    exact ⟨m, hle (Ideal.pow_mem_pow hx m)⟩
  have hrad_eq : K.radical = P := le_antisymm hrad_le hP_le_rad
  refine Ideal.isPPrimary_iff.mpr ⟨Ideal.isPrimary_iff.mpr ⟨hne_top, ?_⟩, hrad_eq⟩
  intro a b hab
  rw [hrad_eq]
  exact hprim hab

/-- **Primary kernel into an injective hull `E(R ⧸ P)` (`Main.tex:253-260`).** Let `P` be a prime
ideal of a commutative ring `R`, `ι : (R ⧸ P) →ₗ[R] E` an injective envelope of `R ⧸ P`, and
`f : R →ₗ[R] E` a nonzero `R`-linear map such that `P ^ m` annihilates `f`. Then `LinearMap.ker f`
is a `P`-primary ideal of `R` (`Ideal.IsPPrimary (LinearMap.ker f : Ideal R) P`) and
`P ^ m ≤ LinearMap.ker f`. -/
theorem isPPrimary_ker_of_to_injectiveEnvelope
    {P : Ideal R} [hP : P.IsPrime] {E : Type v} [AddCommGroup E] [Module R E]
    {ι : (R ⧸ P) →ₗ[R] E} (hE : TauCeti.IsInjectiveEnvelope ι)
    {f : R →ₗ[R] E} (hf_ne : f ≠ 0) {m : ℕ} (hfm : IdealAnnihilatesMap (P ^ m) f) :
    Ideal.IsPPrimary (LinearMap.ker f : Ideal R) P ∧ P ^ m ≤ LinearMap.ker f :=
  isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary hP.isPPrimary_self hE hf_ne hfm

/-- **Theorem 2.2 for a single regular element (`t = 1`, , `Main.tex:206-236`).** Let `R` be a
commutative ring, `x : R` a
regular element (`IsSMulRegular R x`), `\Lambda : \mathrm{Fin}\ k \to \mathrm{Ideal}\ R` a finite
family of ideals with injective `R`-modules `E i` (`Module.Injective R (E i)`), and
`\varphi_1 : R ⧸ Ideal.span {x} →ₗ[R] ∀ i, E i` an injective `R`-linear map. Let `C : ℕ` satisfy
`IdealAnnihilatesMap (Λ i ^ C) ((LinearMap.proj i).comp φ₁)` and
`Ideal.span {x} ⊓ Λ i ^ (h + C) ≤ Ideal.span {x} * Λ i ^ h` for all `i : Fin k` and `h : ℕ`. Then
for every `n : ℕ` with `1 ≤ n`, there exists `m ≥ 1` and an injective `R`-linear map
`\varphi_n : R ⧸ Ideal.span {x ^ n} →ₗ[R] Fin m → ∀ i, E i` such that for every `j : Fin m` and
`i : Fin k`, `\Lambda i ^ (C * n)` annihilates `(LinearMap.proj i).comp ((LinearMap.proj j).comp
φ_n)`. -/
theorem embedding_regular_element_into_injective_modules [Small.{v} R]
    {x : R} (hx : IsSMulRegular R x)
    {k : ℕ} (Λ : Fin k → Ideal R) (E : Fin k → Type v)
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, Module.Injective R (E i)]
    (φ₁ : (R ⧸ Ideal.span {x}) →ₗ[R] ∀ i, E i) (hφ₁_inj : Function.Injective φ₁)
    {C : ℕ}
    (hC_init : ∀ i : Fin k, IdealAnnihilatesMap (Λ i ^ C) ((LinearMap.proj i).comp φ₁))
    (hC_ar : ∀ (i : Fin k) (h : ℕ), Ideal.span {x} ⊓ Λ i ^ (h + C) ≤ Ideal.span {x} * Λ i ^ h)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (φ_n : (R ⧸ Ideal.span {x ^ n}) →ₗ[R] Fin m → ∀ i, E i),
      1 ≤ m ∧ Function.Injective φ_n ∧
      ∀ (j : Fin m) (i : Fin k),
        IdealAnnihilatesMap (Λ i ^ (C * n))
          ((LinearMap.proj i).comp ((LinearMap.proj j).comp φ_n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero =>
    have hspan_eq : Ideal.span {x ^ (0 + 1)} = Ideal.span {x} := by simp
    let eQuot := Submodule.quotEquivOfEq (Ideal.span {x ^ (0 + 1)}) (Ideal.span {x}) hspan_eq
    refine ⟨1, LinearMap.pi (fun _ : Fin 1 ↦ φ₁.comp eQuot.toLinearMap), le_rfl, ?_, ?_⟩
    · intro a b hab
      have hab' := congrFun hab 0
      exact eQuot.injective (hφ₁_inj hab')
    · intro j i
      have hC0 : C * (0 + 1) = C := by ring
      rw [hC0, idealAnnihilatesMap_iff_forall_apply]
      intro a ha q
      exact idealAnnihilatesMap_iff_forall_apply.mp (hC_init i) a ha (eQuot q)
  | succ d ih =>
    obtain ⟨m, φ_m, _, hφ_m_inj, hφ_m_ann⟩ := ih (Nat.le_add_left 1 d)
    have hlift_each : ∀ (j : Fin m) (i : Fin k),
        ∃ ψ : (R ⧸ Ideal.span {x ^ (d + 1 + 1)}) →ₗ[R] E i,
          (∀ r : R, ψ (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1 + 1)}) (x * r)) =
            φ_m (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1)}) r) j i) ∧
          IdealAnnihilatesMap (Λ i ^ (C * (d + 1 + 1))) ψ := by
      intro j i
      let φ_ji : R →ₗ[R] E i :=
        ((LinearMap.proj i).comp ((LinearMap.proj j).comp φ_m)).comp
          (Submodule.mkQ (Ideal.span {x ^ (d + 1)}))
      have hφ_ji_ann : IdealAnnihilatesMap (Λ i ^ (C * (d + 1))) φ_ji := by
        rw [idealAnnihilatesMap_iff_forall_apply]
        intro a ha r
        exact idealAnnihilatesMap_iff_forall_apply.mp (hφ_m_ann j i) a ha
          (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1)}) r)
      obtain ⟨ψ₀, hψ₀_eq, hψ₀_ann⟩ :=
        sharps_lemma_of_isSMulRegular hx (Λ i) (hC_ar i) φ_ji hφ_ji_ann
      have hψ₀_ker : Ideal.span {x ^ (d + 1 + 1)} ≤ LinearMap.ker ψ₀ := by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, pow_succ', ← smul_eq_mul,
          map_smul, ← LinearMap.smul_apply, ← hψ₀_eq]
        change φ_m (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1)}) (x ^ (d + 1))) j i = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
        rfl
      refine ⟨Submodule.liftQ (Ideal.span {x ^ (d + 1 + 1)}) ψ₀ hψ₀_ker, fun r ↦ ?_, ?_⟩
      · change ψ₀ (x * r) = φ_ji r
        rw [← smul_eq_mul, map_smul, ← LinearMap.smul_apply, ← hψ₀_eq]
      · rw [idealAnnihilatesMap_iff_forall_apply]
        intro a ha q
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [mul_add C (d + 1) 1, mul_one] at ha
        exact idealAnnihilatesMap_iff_forall_apply.mp hψ₀_ann a ha r
    choose ψ hψ_comm hψ_ann using hlift_each
    let ψ_prod : (R ⧸ Ideal.span {x ^ (d + 1 + 1)}) →ₗ[R] Fin m → ∀ i, E i :=
      LinearMap.pi fun j ↦ LinearMap.pi fun i ↦ ψ j i
    have hle_span : Ideal.span {x ^ (d + 1 + 1)} ≤ Ideal.span {x} := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, pow_succ']
      exact dvd_mul_right x (x ^ (d + 1))
    let π : (R ⧸ Ideal.span {x ^ (d + 1 + 1)}) →ₗ[R] R ⧸ Ideal.span {x} :=
      Submodule.factor hle_span
    let φ_next : (R ⧸ Ideal.span {x ^ (d + 1 + 1)}) →ₗ[R] Fin (m + 1) → ∀ i, E i :=
      LinearMap.pi fun j ↦
        Fin.lastCases (φ₁.comp π) (fun j₀ ↦ (LinearMap.proj j₀).comp ψ_prod) j
    refine ⟨m + 1, φ_next, Nat.le_add_left 1 m, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.mem_ker] at hq
      have hlast : φ₁ (Ideal.Quotient.mk (Ideal.span {x}) r) = 0 := by
        have h := congrFun hq (Fin.last m)
        simp only [φ_next, LinearMap.pi_apply, Fin.lastCases_last] at h
        exact h
      have hr_mem : r ∈ Ideal.span {x} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (hφ₁_inj (hlast.trans φ₁.map_zero.symm))
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr_mem
      have hcast : φ_m (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1)}) s) = 0 := by
        ext j i
        have hj : ψ j i (Ideal.Quotient.mk (Ideal.span {x ^ (d + 1 + 1)}) (x * s)) = 0 := by
          have h := congrFun (congrFun hq (Fin.castSucc j)) i
          simp only [φ_next, LinearMap.pi_apply, Fin.lastCases_castSucc] at h
          exact h
        rwa [hψ_comm j i s] at hj
      have hs_mem : s ∈ Ideal.span {x ^ (d + 1)} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (hφ_m_inj (hcast.trans φ_m.map_zero.symm))
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hs_mem
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨u, by ring⟩
    · intro j i
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have hle_pow : Λ i ^ (C * (d + 1 + 1)) ≤ Λ i ^ C :=
          Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right C (by omega))
        refine IdealAnnihilatesMap.mono_left hle_pow ?_
        rw [idealAnnihilatesMap_iff_forall_apply]
        intro a ha q
        simp only [φ_next, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
          Fin.lastCases_last]
        exact idealAnnihilatesMap_iff_forall_apply.mp (hC_init i) a ha (π q)
      · rw [idealAnnihilatesMap_iff_forall_apply]
        intro a ha q
        simp only [φ_next, ψ_prod, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
          Fin.lastCases_castSucc]
        exact idealAnnihilatesMap_iff_forall_apply.mp (hψ_ann j₀ i) a ha q

/-- **Swanson's Theorem for a single regular element (`t = 1` case of Corollary 2.3 / Theorem 1.1,
`Main.tex:118-125, 238-261`).** Let `R` be a commutative Noetherian ring and `x : R` a regular
element (`IsSMulRegular R x`). There exist a finite set of prime ideals `\Lambda : Finset (Ideal R)`
and a constant `C : ℕ` (`1 ≤ C`) such that for every `n : ℕ` with `1 ≤ n`, there exists a finite
set of primary ideals `S : Finset (Ideal R)` such that `S.inf id = Ideal.span {x ^ n}` and every
`Q ∈ S` is primary with `Q.radical ∈ Λ` and `Q.radical ^ (C * n) ≤ Q`. -/
theorem swanson_theorem_for_regular_element [IsNoetherianRing R]
    {x : R} (hx : IsSMulRegular R x) :
    ∃ (Λ : Finset (Ideal R)) (C : ℕ),
      (∀ P ∈ Λ, P.IsPrime) ∧ 1 ≤ C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ S : Finset (Ideal R),
          S.inf id = Ideal.span {x ^ n} ∧
          ∀ Q ∈ S, Q.IsPrimary ∧ Q.radical ∈ Λ ∧ Q.radical ^ (C * n) ≤ Q := by
  classical
  -- Take a primary decomposition `S₁` of `(x)` in the Noetherian ring `R`.
  obtain ⟨S₁, hS₁_inf, hS₁_prim⟩ := Ideal.exists_primary_decomposition (Ideal.span {x})
  let k : ℕ := S₁.card
  let eFin : Fin k ≃ S₁ := (Finset.equivFin S₁).symm
  let Q_of : Fin k → Ideal R := fun i ↦ (eFin i).1
  let Λ_of : Fin k → Ideal R := fun i ↦ (Q_of i).radical
  have hQ_pprim : ∀ i : Fin k, (Q_of i).IsPPrimary (Λ_of i) :=
    fun i ↦ ⟨hS₁_prim (eFin i).2, rfl⟩
  let Λ : Finset (Ideal R) := S₁.image Ideal.radical
  have hΛ_mem : ∀ i : Fin k, Λ_of i ∈ Λ :=
    fun i ↦ Finset.mem_image_of_mem Ideal.radical (eFin i).2
  have hΛ_prime : ∀ P ∈ Λ, P.IsPrime := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨Q, hQ, rfl⟩
    exact Ideal.isPrime_radical (hS₁_prim hQ)
  -- For each `i : Fin k`, choose an injective envelope `ι_i : R ⧸ Q_i →ₗ[R] E_i`.
  choose E hEadd hEmod ι hι using
    fun i : Fin k ↦ TauCeti.exists_isInjectiveEnvelope R (R ⧸ Q_of i)
  have hEinj : ∀ i : Fin k, Module.Injective R (E i) := fun i ↦ (hι i).moduleInjective
  -- For each `i : Fin k`, choose `c_i ≥ 1` satisfying `(Λ_i)^{c_i} ≤ Q_i` and Artin-Rees.
  have hQ_pow : ∀ i : Fin k, ∃ c : ℕ, 1 ≤ c ∧
      Λ_of i ^ c ≤ Q_of i ∧
      ∀ h : ℕ, Ideal.span {x} ⊓ Λ_of i ^ (h + c) ≤ Ideal.span {x} * Λ_of i ^ h := by
    intro i
    obtain ⟨c₁, hc₁⟩ := Ideal.exists_radical_pow_le_of_fg (Q_of i) (IsNoetherian.noetherian _)
    obtain ⟨c₂, hc₂⟩ := exists_artinRees_span_singleton x (Λ_of i)
    refine ⟨max 1 (max c₁ c₂), le_max_left 1 _, ?_, fun h ↦ ?_⟩
    · exact (Ideal.pow_le_pow_right (le_trans (le_max_left c₁ c₂) (le_max_right 1 _))).trans hc₁
    · exact artinRees_span_singleton_mono (fun m ↦ (hc₂ m).2)
        (le_trans (le_max_right c₁ c₂) (le_max_right 1 _)) h
  choose cFN hc_pos hc_rad hc_ar using hQ_pow
  let C : ℕ := (Finset.univ : Finset (Fin k)).sup cFN + 1
  have hC_pos : 1 ≤ C := Nat.le_add_left 1 _
  have hle_C : ∀ i : Fin k, cFN i ≤ C :=
    fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  -- Construct the initial embedding `φ₁ : R ⧸ (x) →ₗ[R] ∀ i : Fin k, E i`.
  have hle_Q : ∀ i : Fin k, Ideal.span {x} ≤ Q_of i := by
    intro i
    rw [← hS₁_inf]
    exact Finset.inf_le (eFin i).2
  let φ₁ : (R ⧸ Ideal.span {x}) →ₗ[R] ∀ i : Fin k, E i :=
    LinearMap.pi fun i ↦ (ι i).comp (Submodule.factor (hle_Q i))
  have hφ₁_inj : Function.Injective φ₁ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker] at hq
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hS₁_inf, Submodule.mem_finsetInf]
    intro Q hQ
    let i : Fin k := eFin.symm ⟨Q, hQ⟩
    have hi : Q_of i = Q := by simp [Q_of, i]
    have hqi : ι i (Ideal.Quotient.mk (Q_of i) r) = 0 := congrFun hq i
    have hrmem : r ∈ Q_of i :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((hι i).injective (hqi.trans (ι i).map_zero.symm))
    rwa [hi] at hrmem
  have hC_init : ∀ i : Fin k, IdealAnnihilatesMap (Λ_of i ^ C) ((LinearMap.proj i).comp φ₁) := by
    intro i
    rw [idealAnnihilatesMap_iff_forall_apply]
    intro a ha q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have haQ : a ∈ Q_of i := (Ideal.pow_le_pow_right (hle_C i)).trans (hc_rad i) ha
    change a • ι i (Ideal.Quotient.mk (Q_of i) r) = 0
    rw [← map_smul]
    change ι i (Ideal.Quotient.mk (Q_of i) (a * r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ haQ), map_zero]
  have hC_ar : ∀ (i : Fin k) (h : ℕ),
      Ideal.span {x} ⊓ Λ_of i ^ (h + C) ≤ Ideal.span {x} * Λ_of i ^ h :=
    fun i h ↦ artinRees_span_singleton_mono (hc_ar i) (hle_C i) h
  refine ⟨Λ, C, hΛ_prime, hC_pos, fun n hn ↦ ?_⟩
  -- Apply Theorem 2.2 (`t = 1`) to obtain `φ_n : R ⧸ (x^n) ↪ (⨁_{i} E_i)^m`.
  obtain ⟨m, φ_n, _, hφ_n_inj, hφ_n_ann⟩ :=
    embedding_regular_element_into_injective_modules hx Λ_of E φ₁ hφ₁_inj hC_init hC_ar n hn
  let f : ∀ p : Fin m × Fin k, R →ₗ[R] E p.2 :=
    fun p ↦ ((LinearMap.proj p.2).comp ((LinearMap.proj p.1).comp φ_n)).comp
      (Submodule.mkQ (Ideal.span {x ^ n}))
  let active : Finset (Fin m × Fin k) :=
    Finset.univ.filter fun p ↦ f p ≠ 0
  let S : Finset (Ideal R) := active.image fun p ↦ (LinearMap.ker (f p) : Ideal R)
  refine ⟨S, ?_, ?_⟩
  · ext r
    rw [Submodule.mem_finsetInf]
    simp only [S, Finset.mem_image, id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      active, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
    refine ⟨fun hr ↦ ?_, fun hr p _ ↦ ?_⟩
    · have hq0 : φ_n (Ideal.Quotient.mk (Ideal.span {x ^ n}) r) = 0 := by
        ext j i
        by_cases hfp : f (j, i) = 0
        · change f (j, i) r = 0
          rw [hfp, LinearMap.zero_apply]
        · exact hr (j, i) hfp
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hφ_n_inj (hq0.trans φ_n.map_zero.symm))
    · change ((LinearMap.proj p.2).comp ((LinearMap.proj p.1).comp φ_n))
        (Ideal.Quotient.mk (Ideal.span {x ^ n}) r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    have hfp_ann : IdealAnnihilatesMap (Λ_of p.2 ^ (C * n)) (f p) := by
      rw [idealAnnihilatesMap_iff_forall_apply]
      intro a ha r
      exact idealAnnihilatesMap_iff_forall_apply.mp (hφ_n_ann p.1 p.2) a ha
        (Ideal.Quotient.mk (Ideal.span {x ^ n}) r)
    obtain ⟨hker_pprim, hker_pow⟩ :=
      isPPrimary_ker_of_to_injectiveEnvelope_of_isPPrimary (hQ_pprim p.2) (hι p.2) hp.2 hfp_ann
    refine ⟨hker_pprim.isPrimary, ?_, ?_⟩
    · rw [hker_pprim.radical_eq]
      exact hΛ_mem p.2
    · rwa [hker_pprim.radical_eq]

end Papers.arxiv_2301_02285
