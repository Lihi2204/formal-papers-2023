module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Polstra, "Primary Decompositions of
   Regular Sequences", arXiv:2301.02285, https://arxiv.org/abs/2301.02285v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Primary Decompositions of Regular Sequences
- Author: Thomas Polstra
- Copyright: Copyright © 2023 Thomas Polstra
- Source: https://arxiv.org/abs/2301.02285v1 (arXiv:2301.02285v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Provided "as-is" without warranties of any kind (CC BY 4.0 §5).
- Adaptation notice: AI-generated Lean 4 formalization and mathematical commentary adapted from
  the source preprint; changes were made (formalized in Lean 4 with documentation and errata notes).
- Non-endorsement: The original author does not endorse this adaptation or its use.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import Papers.arxiv_2301_02285.SharpsLemma
public import Papers.arxiv_2301_02285.RegularSequenceColon

/-!
# Counterexample and Disproof of Theorem 2.2 for Regular Sequences of Length $t \ge 2$

This module formalizes a refutation of Theorem 2.2
(, `Main.tex:206-217`) of
Thomas Polstra, *"Primary Decompositions of Regular Sequences"* (`arXiv:2301.02285v1`), for
regular sequences of length $t \ge 2$, together with a joint non-vacuity witness showing that all
standing and local hypotheses of Theorem 2.2 hold simultaneously on the counterexample.

## Mathematical mechanism of the counterexample

In the proof of Theorem 2.2 (`Main.tex:226-235`), the induction step from $\underline{n}'$ to
$\underline{n} = \underline{n}' + e_i$ applies Lemma 2.1 to each
component of $\varphi_{\underline{n}'}$ treated as an $R$-linear map $R \to E_R(R/P)$ annihilated
by $x_i^{n_i'}$ and $P^{C|\underline{n}'|}$. Lemma 2.1 produces an $R$-linear map
$\psi : R \to E_R(R/P)$ satisfying $x_i \psi = \varphi_{\underline{n}'}$ and
$P^{C|\underline{n}'+e_i|} \psi = 0$. While $x_i \psi = \varphi_{\underline{n}'}$ guarantees that
$\psi(x_i^{n_i'+1}) = 0$, it does not guarantee that $\psi(x_j^{n_j'}) = 0$ for coordinates
$j \neq i$, so $\psi$ need not factor through $R/(\underline{x}^{\underline{n}'+e_i})$.

Moreover, the statement of Theorem 2.2 itself is false for $t = 2$:
- Let $R = \mathbb{Q}[X_0, X_1]$ (`MvPolynomial (Fin 2) ℚ`), a commutative Noetherian domain.
- Let $\underline{x} = (x_1, x_2) = (X_0, X_0 + X_1^2)$, a permutable regular sequence in $R$.
- Let $\Lambda = [P]$ (`k = 1`) where $P = (X_0, X_1)$ (`MvPolynomial.idealOfVars (Fin 2) ℚ`), a
  maximal (hence prime) ideal of $R$.
- For $\underline{1} = (1, 1)$, $(\underline{x}^{\underline{1}}) = (X_0, X_0 + X_1^2) =
  (X_0, X_1^2)$ is $P$-primary and $R/(\underline{x}^{\underline{1}})$ embeds $R$-linearly via an
  injection $\varphi_{\underline{1}} : R/(\underline{x}^{\underline{1}}) \hookrightarrow E_R(R/P)$.
- Taking $C = 1$:
  1. $P^{C|\underline{1}|} = P^2 = (X_0^2, X_0 X_1, X_1^2) \subseteq (X_0, X_1^2) =
     (\underline{x}^{\underline{1}})$, so $P^{C|\underline{1}|} \varphi_{\underline{1}} = 0$;
  2. for both $i \in \{1, 2\}$ and all $h \in \mathbb{N}$,
     $(x_i) \cap P^{h+1} = x_i P^h \subseteq x_i P^h$, because both $x_1 = X_0$ and
     $x_2 = X_0 + X_1^2$ have lowest homogeneous component $X_0$ of total degree $1$.
- Yet for $\underline{n} = (1, 2) \in \mathbb{N}_{\ge 1}^{\oplus 2}$, we have $C|\underline{n}| = 3$
  and $X_1^3 \in P^3$, while $X_1^3 \notin (X_0, (X_0 + X_1^2)^2) = (X_0, X_1^4) =
  (\underline{x}^{(1, 2)})$. Since any injection
  $\varphi_{(1, 2)} : R/(\underline{x}^{(1, 2)}) \to \bigoplus E_R(R/P)$ whose components are
  annihilated by $P^3$ must vanish on $P^3 / (\underline{x}^{(1, 2)})$, no such injection exists.

## Main declarations

* `Papers.arxiv_2301_02285.CounterexampleRing`,
  `Papers.arxiv_2301_02285.counterexamplePrime`,
  `Papers.arxiv_2301_02285.counterexampleSeq`: the ring $\mathbb{Q}[X_0, X_1]$, prime ideal
  $P = (X_0, X_1)$, and permutable regular sequence $\underline{x} = (X_0, X_0 + X_1^2)$.
* `Papers.arxiv_2301_02285.isPermutableRegular_counterexampleSeq`,
  `Papers.arxiv_2301_02285.counterexampleSeq_artinRees`,
  `Papers.arxiv_2301_02285.exists_counterexample_initial_embedding`: verification of all standing
  and local hypotheses of Theorem 2.2 with $C = 1$.
* `Papers.arxiv_2301_02285.X1_pow_three_mem_counterexamplePrime_pow`,
  `Papers.arxiv_2301_02285.X1_pow_three_notMem_seqPowIdeal_one_two`: membership in $P^3$ and
  non-membership in $(\underline{x}^{(1, 2)})$ for $X_1^3$.
* `Papers.arxiv_2301_02285.not_embedding_regular_sequences_into_injective_modules`: disproof of
  Theorem 2.2 (,
  `Main.tex:206-217`) for $t \ge 2$.
* `Papers.arxiv_2301_02285.embedding_regular_sequences_hypotheses_nonvacuous`: joint non-vacuity
  witness for all standing and local hypotheses of Theorem 2.2.

## Source correspondence

* `Main.tex` (`arXiv:2301.02285v1`):
  - Theorem 2.2 (,
    `Main.tex:206-217`): refuted for $t \ge 2$ by
    `not_embedding_regular_sequences_into_injective_modules` and shown jointly non-vacuous by
    `embedding_regular_sequences_hypotheses_nonvacuous`.

## Formalization Notes

* Theorem 2.2 (,
  `Main.tex:206-217`) is false as stated for regular sequences of length $t \ge 2$; its induction
  step at `Main.tex:226-235` fails because a Sharp's-lemma lift $\psi$ with $x_i \psi = \varphi$
  need not vanish on $x_j^{n_j'}$ for $j \neq i$. General-$t$ Corollary 2.3 (`Main.tex:238-245`)
  and Theorem 1.1 (`Main.tex:118-125`) depend on Theorem 2.2 and are omitted. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_02285

open MvPolynomial

/-- The commutative Noetherian polynomial ring $R = \mathbb{Q}[X_0, X_1]$ on which the
counterexample to Theorem 2.2 (`Main.tex:206-217`) is constructed. -/
abbrev CounterexampleRing : Type := MvPolynomial (Fin 2) ℚ

/-- The prime ideal $P = (X_0, X_1) \subset \mathbb{Q}[X_0, X_1]$. -/
noncomputable def counterexamplePrime : Ideal CounterexampleRing :=
  MvPolynomial.idealOfVars (Fin 2) ℚ

/-- The ideal $P = (X_0, X_1)$ is a prime ideal of $\mathbb{Q}[X_0, X_1]$. -/
theorem counterexamplePrime_isPrime : counterexamplePrime.IsPrime :=
  MvPolynomial.isPrime_idealOfVars (Fin 2) ℚ

/-- The standard variable sequence $(X_0, X_1)$ in $\mathbb{Q}[X_0, X_1]$. -/
noncomputable def stdRegularSeq : Fin 2 → CounterexampleRing :=
  MvPolynomial.X

/-- The permutable regular sequence $\underline{x} = (X_0, X_0 + X_1^2)$ in
$\mathbb{Q}[X_0, X_1]$. -/
noncomputable def counterexampleSeq : Fin 2 → CounterexampleRing :=
  ![MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2]

@[simp]
theorem counterexampleSeq_zero :
    counterexampleSeq 0 = MvPolynomial.X 0 := by
  unfold counterexampleSeq
  rfl

@[simp]
theorem counterexampleSeq_one :
    counterexampleSeq 1 = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 := by
  unfold counterexampleSeq
  rfl

/-- For the standard variable sequence $(X_0, X_1)$, the ideal $(\underline{y}^{\underline{1}})$
coincides with $P = (X_0, X_1)$. -/
theorem seqPowIdeal_stdRegularSeq_onesVec :
    seqPowIdeal stdRegularSeq (onesVec 2) = counterexamplePrime := by
  rw [seqPowIdeal_eq_span_range, seqPow_onesVec]
  rfl

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private noncomputable def killX0 : CounterexampleRing →+* CounterexampleRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1]

private noncomputable def killX1 : CounterexampleRing →+* CounterexampleRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0]

private noncomputable def subX0 : CounterexampleRing →+* CounterexampleRing :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![-MvPolynomial.X 1 ^ 2, MvPolynomial.X 1]

private theorem sub_killX0_mem_span (f : CounterexampleRing) :
    f - killX0 f ∈ Ideal.span {MvPolynomial.X 0} := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [killX0]
  | add p q hp hq =>
    have hrewrite : p + q - killX0 (p + q) = (p - killX0 p) + (q - killX0 q) := by
      rw [map_add]
      ring
    rw [hrewrite]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rcases fin_two_cases i with rfl | rfl
    · have h0 : killX0 (p * MvPolynomial.X 0) = 0 := by simp [killX0]
      rw [h0, sub_zero, mul_comm]
      exact Ideal.mem_span_singleton.mpr ⟨p, rfl⟩
    · have h1 : p * MvPolynomial.X 1 - killX0 (p * MvPolynomial.X 1) =
          (p - killX0 p) * MvPolynomial.X 1 := by
        simp [killX0, sub_mul]
      rw [h1]
      exact Ideal.mul_mem_right _ _ hp

private theorem mem_span_X0_iff (f : CounterexampleRing) :
    f ∈ Ideal.span {MvPolynomial.X 0} ↔ killX0 f = 0 := by
  constructor
  · intro hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [killX0]
  · intro hf
    have hmem := sub_killX0_mem_span f
    rwa [hf, sub_zero] at hmem

private theorem sub_killX1_mem_span (f : CounterexampleRing) :
    f - killX1 f ∈ Ideal.span {MvPolynomial.X 1} := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [killX1]
  | add p q hp hq =>
    have hrewrite : p + q - killX1 (p + q) = (p - killX1 p) + (q - killX1 q) := by
      rw [map_add]
      ring
    rw [hrewrite]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rcases fin_two_cases i with rfl | rfl
    · have h0 : p * MvPolynomial.X 0 - killX1 (p * MvPolynomial.X 0) =
          (p - killX1 p) * MvPolynomial.X 0 := by
        simp [killX1, sub_mul]
      rw [h0]
      exact Ideal.mul_mem_right _ _ hp
    · have h1 : killX1 (p * MvPolynomial.X 1) = 0 := by simp [killX1]
      rw [h1, sub_zero, mul_comm]
      exact Ideal.mem_span_singleton.mpr ⟨p, rfl⟩

private theorem mem_span_X1_iff (f : CounterexampleRing) :
    f ∈ Ideal.span {MvPolynomial.X 1} ↔ killX1 f = 0 := by
  constructor
  · intro hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [killX1]
  · intro hf
    have hmem := sub_killX1_mem_span f
    rwa [hf, sub_zero] at hmem

private theorem sub_subX0_mem_span (f : CounterexampleRing) :
    f - subX0 f ∈ Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2} := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [subX0]
  | add p q hp hq =>
    have hrewrite : p + q - subX0 (p + q) = (p - subX0 p) + (q - subX0 q) := by
      rw [map_add]
      ring
    rw [hrewrite]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rcases fin_two_cases i with rfl | rfl
    · have h0 : subX0 (MvPolynomial.X 0) = -MvPolynomial.X 1 ^ 2 := by simp [subX0]
      have hrewrite : p * MvPolynomial.X 0 - subX0 (p * MvPolynomial.X 0) =
          (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) * p -
            (p - subX0 p) * MvPolynomial.X 1 ^ 2 := by
        rw [map_mul, h0]
        ring
      rw [hrewrite]
      exact Ideal.sub_mem _
        (Ideal.mem_span_singleton.mpr ⟨p, rfl⟩)
        (Ideal.mul_mem_right _ _ hp)
    · have h1 : subX0 (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [subX0]
      have hrewrite : p * MvPolynomial.X 1 - subX0 (p * MvPolynomial.X 1) =
          (p - subX0 p) * MvPolynomial.X 1 := by
        rw [map_mul, h1]
        ring
      rw [hrewrite]
      exact Ideal.mul_mem_right _ _ hp

private theorem mem_span_X0_add_X1_sq_iff (f : CounterexampleRing) :
    f ∈ Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2} ↔ subX0 f = 0 := by
  constructor
  · intro hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    have hgen : subX0 (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) = 0 := by
      simp [subX0]
    rw [map_mul, hgen, zero_mul]
  · intro hf
    have hmem := sub_subX0_mem_span f
    rwa [hf, sub_zero] at hmem

private theorem X_ne_zero (i : Fin 2) : (MvPolynomial.X i : CounterexampleRing) ≠ 0 :=
  MvPolynomial.X_ne_zero i

private theorem X1_sq_ne_zero : (MvPolynomial.X 1 ^ 2 : CounterexampleRing) ≠ 0 :=
  pow_ne_zero 2 (X_ne_zero 1)

private theorem X0_add_X1_sq_ne_zero :
    (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 : CounterexampleRing) ≠ 0 := by
  intro h
  have h1 : killX0 (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) = 0 := by rw [h, map_zero]
  have h2 : killX0 (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) = MvPolynomial.X 1 ^ 2 := by
    simp [killX0]
  exact X1_sq_ne_zero (h2.symm.trans h1)

private theorem isRegular_pair_of_kill {a b : CounterexampleRing}
    (ha : a ≠ 0)
    (hregular : ∀ f : CounterexampleRing, b * f ∈ Ideal.span {a} → f ∈ Ideal.span {a})
    (hproper : Ideal.ofList [a, b] ≠ ⊤) :
    RingTheory.Sequence.IsRegular CounterexampleRing [a, b] := by
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨fun x y hxy ↦ mul_left_cancel₀ ha hxy, ?_,
      RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
    rw [isSMulRegular_on_quot_iff_lsmul_comap_le]
    intro f hf
    rw [Submodule.mem_comap, LinearMap.lsmul_apply] at hf
    rcases (Submodule.mem_smul_pointwise_iff_exists (b • f) a ⊤).mp hf with ⟨w, _, hw⟩
    have hbf : b * f ∈ Ideal.span {a} :=
      Ideal.mem_span_singleton.mpr ⟨w, by simpa [smul_eq_mul] using hw.symm⟩
    rcases Ideal.mem_span_singleton.mp (hregular f hbf) with ⟨z, hz⟩
    exact (Submodule.mem_smul_pointwise_iff_exists f a ⊤).mpr
      ⟨z, Submodule.mem_top, by simpa [smul_eq_mul] using hz.symm⟩
  · intro htop
    apply hproper
    have htop' : (⊤ : Ideal CounterexampleRing) = Ideal.ofList [a, b] := by
      simpa [smul_eq_mul] using htop
    exact htop'.symm

private theorem ofList_pair_ne_top {a b : CounterexampleRing}
    (ha : MvPolynomial.constantCoeff a = 0) (hb : MvPolynomial.constantCoeff b = 0) :
    Ideal.ofList [a, b] ≠ ⊤ := by
  intro htop
  have hle : Ideal.ofList [a, b] ≤
      RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ)) := by
    rw [Ideal.ofList, Ideal.span_le]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have h1 : (1 : CounterexampleRing) ∈
      RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ)) :=
    hle (htop.symm ▸ Submodule.mem_top)
  simp [RingHom.mem_ker] at h1

private theorem perm_pair_cases {α : Type*} {l : List α} {a b : α}
    (h : l.Perm [a, b]) : l = [a, b] ∨ l = [b, a] := by
  have hlen : l.length = 2 := by simpa using h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hx_mem : x ∈ [a, b] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
    rcases hx_mem with rfl | rfl
    · have hy : [y].Perm [b] := h.cons_inv
      have hy_mem : y ∈ [b] := hy.subset (by simp)
      simp only [List.mem_singleton] at hy_mem
      subst hy_mem
      exact Or.inl rfl
    · have hswap : [x, y].Perm [x, a] := h.trans (List.Perm.swap x a [])
      have hy : [y].Perm [a] := hswap.cons_inv
      have hy_mem : y ∈ [a] := hy.subset (by simp)
      simp only [List.mem_singleton] at hy_mem
      subst hy_mem
      exact Or.inr rfl
  · simp at hlen

/-- The variable sequence $(X_0, X_1)$ is a permutable regular sequence in
$\mathbb{Q}[X_0, X_1]$. -/
theorem isPermutableRegular_stdRegularSeq :
    IsPermutableRegular stdRegularSeq := by
  rw [isPermutableRegular_iff]
  intro l hl
  have hlist : List.ofFn stdRegularSeq = [MvPolynomial.X 0, MvPolynomial.X 1] := by
    simp [List.ofFn_succ, stdRegularSeq]
  rw [hlist] at hl
  rcases perm_pair_cases hl with rfl | rfl
  · refine isRegular_pair_of_kill (X_ne_zero 0) (fun f hf ↦ ?_)
      (ofList_pair_ne_top (by simp) (by simp))
    rw [mem_span_X0_iff] at hf ⊢
    have hkill : killX0 (MvPolynomial.X 1 * f) = MvPolynomial.X 1 * killX0 f := by simp [killX0]
    rw [hkill] at hf
    exact (mul_eq_zero.mp hf).resolve_left (X_ne_zero 1)
  · refine isRegular_pair_of_kill (X_ne_zero 1) (fun f hf ↦ ?_)
      (ofList_pair_ne_top (by simp) (by simp))
    rw [mem_span_X1_iff] at hf ⊢
    have hkill : killX1 (MvPolynomial.X 0 * f) = MvPolynomial.X 0 * killX1 f := by simp [killX1]
    rw [hkill] at hf
    exact (mul_eq_zero.mp hf).resolve_left (X_ne_zero 0)

/-- The sequence $\underline{x} = (X_0, X_0 + X_1^2)$ is a permutable regular sequence in
$\mathbb{Q}[X_0, X_1]$. -/
theorem isPermutableRegular_counterexampleSeq :
    IsPermutableRegular counterexampleSeq := by
  rw [isPermutableRegular_iff]
  intro l hl
  have hlist : List.ofFn counterexampleSeq =
      [MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2] := by
    simp [List.ofFn_succ]
  rw [hlist] at hl
  rcases perm_pair_cases hl with rfl | rfl
  · refine isRegular_pair_of_kill (X_ne_zero 0) (fun f hf ↦ ?_)
      (ofList_pair_ne_top (by simp) (by simp))
    rw [mem_span_X0_iff] at hf ⊢
    have hkill : killX0 ((MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) * f) =
        MvPolynomial.X 1 ^ 2 * killX0 f := by
      simp [killX0]
    rw [hkill] at hf
    exact (mul_eq_zero.mp hf).resolve_left X1_sq_ne_zero
  · refine isRegular_pair_of_kill X0_add_X1_sq_ne_zero (fun f hf ↦ ?_)
      (ofList_pair_ne_top (by simp) (by simp))
    rw [mem_span_X0_add_X1_sq_iff] at hf ⊢
    have hsub : subX0 (MvPolynomial.X 0 * f) = (-MvPolynomial.X 1 ^ 2) * subX0 f := by
      simp [subX0]
    rw [hsub] at hf
    exact (mul_eq_zero.mp hf).resolve_left (neg_ne_zero.mpr X1_sq_ne_zero)

/-- The sequence $\underline{x} = (X_0, X_0 + X_1^2)$ is a regular sequence in
$\mathbb{Q}[X_0, X_1]$ in the sense of `RingTheory.Sequence.IsRegular`. -/
theorem isRegular_counterexampleSeq :
    RingTheory.Sequence.IsRegular CounterexampleRing (List.ofFn counterexampleSeq) :=
  isPermutableRegular_counterexampleSeq.isRegular_ofFn

/-- The ideal $(\underline{x}^{\underline{1}}) = (X_0, X_0 + X_1^2)$ equals the ideal
$(X_0, X_1^2) = (\underline{y}^{(1, 2)})$ of the standard variable sequence
$\underline{y} = (X_0, X_1)$. -/
theorem seqPowIdeal_counterexampleSeq_onesVec_eq :
    seqPowIdeal counterexampleSeq (onesVec 2) =
      seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2)) := by
  have hX0_std :
      MvPolynomial.X 0 ∈ seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2)) := by
    have h := pow_mem_seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2)) 0
    have hexp : (onesVec 2 + basisVec (1 : Fin 2)) 0 = 1 := by
      change onesVec 2 0 + basisVec (1 : Fin 2) 0 = 1
      rw [onesVec_apply, basisVec_ne (by decide)]
    simpa [stdRegularSeq, hexp] using h
  have hX1_sq_std :
      MvPolynomial.X 1 ^ 2 ∈ seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2)) := by
    have h := pow_mem_seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2)) 1
    have hexp : (onesVec 2 + basisVec (1 : Fin 2)) 1 = 2 := by
      change onesVec 2 1 + basisVec (1 : Fin 2) 1 = 2
      rw [onesVec_apply, basisVec_self]
    simpa [stdRegularSeq, hexp] using h
  have hX0_ce : MvPolynomial.X 0 ∈ seqPowIdeal counterexampleSeq (onesVec 2) := by
    simpa using pow_mem_seqPowIdeal counterexampleSeq (onesVec 2) 0
  have hX0_add_ce :
      MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 ∈ seqPowIdeal counterexampleSeq (onesVec 2) := by
    simpa using pow_mem_seqPowIdeal counterexampleSeq (onesVec 2) 1
  apply le_antisymm
  · rw [seqPowIdeal_eq_span_range, Ideal.span_le]
    rintro z ⟨i, rfl⟩
    rcases fin_two_cases i with rfl | rfl
    · simpa using hX0_std
    · simpa using Ideal.add_mem _ hX0_std hX1_sq_std
  · rw [seqPowIdeal_eq_span_range, Ideal.span_le]
    rintro z ⟨i, rfl⟩
    rcases fin_two_cases i with rfl | rfl
    · have hexp : (onesVec 2 + basisVec (1 : Fin 2)) 0 = 1 := by
        change onesVec 2 0 + basisVec (1 : Fin 2) 0 = 1
        rw [onesVec_apply, basisVec_ne (by decide)]
      simpa [stdRegularSeq, hexp] using hX0_ce
    · have hexp : (onesVec 2 + basisVec (1 : Fin 2)) 1 = 2 := by
        change onesVec 2 1 + basisVec (1 : Fin 2) 1 = 2
        rw [onesVec_apply, basisVec_self]
      have hsub := Ideal.sub_mem _ hX0_add_ce hX0_ce
      simpa [stdRegularSeq, hexp] using hsub

/-- For $C = 1$, $P^{C|\underline{1}|} = P^2$ is contained in $(\underline{x}^{\underline{1}}) =
(X_0, X_0 + X_1^2)$. -/
theorem counterexamplePrime_pow_two_le_seqPowIdeal_onesVec :
    counterexamplePrime ^ (1 * vecAbs (onesVec 2)) ≤
      seqPowIdeal counterexampleSeq (onesVec 2) := by
  have habs : 1 * vecAbs (onesVec 2) = 2 := by
    rw [vecAbs_onesVec, one_mul]
  have hX0 : MvPolynomial.X 0 ∈ seqPowIdeal counterexampleSeq (onesVec 2) := by
    simpa using pow_mem_seqPowIdeal counterexampleSeq (onesVec 2) 0
  have hX1_sq : MvPolynomial.X 1 ^ 2 ∈ seqPowIdeal counterexampleSeq (onesVec 2) := by
    have h1 : MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 ∈
        seqPowIdeal counterexampleSeq (onesVec 2) := by
      simpa using pow_mem_seqPowIdeal counterexampleSeq (onesVec 2) 1
    simpa using Ideal.sub_mem _ h1 hX0
  rw [habs, sq, Submodule.mul_le]
  intro a ha b hb
  unfold counterexamplePrime MvPolynomial.idealOfVars at ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    rcases fin_two_cases i with rfl | rfl
    · exact Ideal.mul_mem_right b _ hX0
    · unfold counterexamplePrime MvPolynomial.idealOfVars at hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨j, rfl⟩
        rcases fin_two_cases j with rfl | rfl
        · rw [mul_comm]
          exact Ideal.mul_mem_right _ _ hX0
        · simpa [sq] using hX1_sq
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact Ideal.add_mem _ hx hy
      · intro r x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ r hx
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Ideal.add_mem _ hx hy
  · intro r x _ hx
    rw [smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ r hx

private theorem degree_fin2 (m : Fin 2 →₀ ℕ) :
    Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- For both $i \in \{1, 2\}$ and all $h \in \mathbb{N}$, the uniform Artin–Rees inclusion
$(x_i) \cap P^{h+1} \subseteq x_i P^h$ holds with $C = 1$ for
$\underline{x} = (X_0, X_0 + X_1^2)$ and $P = (X_0, X_1)$. -/
theorem counterexampleSeq_artinRees (i : Fin 2) (h : ℕ) :
    Ideal.span {counterexampleSeq i} ⊓ counterexamplePrime ^ (h + 1) ≤
      Ideal.span {counterexampleSeq i} * counterexamplePrime ^ h := by
  rintro z ⟨hz_span, hz_pow⟩
  rcases Ideal.mem_span_singleton.mp hz_span with ⟨g, rfl⟩
  suffices hg : g ∈ counterexamplePrime ^ h by
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (counterexampleSeq i)) hg
  change counterexampleSeq i * g ∈ counterexamplePrime ^ (h + 1) at hz_pow
  rw [counterexamplePrime, MvPolynomial.mem_pow_idealOfVars_iff'] at hz_pow ⊢
  rcases fin_two_cases i with rfl | rfl
  · intro m hm
    rw [counterexampleSeq_zero] at hz_pow
    have hcoeff := MvPolynomial.coeff_X_mul m (0 : Fin 2) g
    rw [← hcoeff]
    apply hz_pow
    rw [map_add, Finsupp.degree_single]
    omega
  · rw [counterexampleSeq_one] at hz_pow
    have hstrong :
        ∀ d : ℕ, d < h → ∀ m : Fin 2 →₀ ℕ, Finsupp.degree m = d → g.coeff m = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd m hm_deg
        have hsum_zero :
            ((MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) * g).coeff
              (Finsupp.single (0 : Fin 2) 1 + m) = 0 := by
          apply hz_pow
          rw [map_add, Finsupp.degree_single, hm_deg]
          omega
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_X_mul] at hsum_zero
        have hX1_sq :
            (MvPolynomial.X 1 ^ 2 * g).coeff (Finsupp.single (0 : Fin 2) 1 + m) = 0 := by
          rw [sq, mul_assoc, MvPolynomial.coeff_X_mul']
          split_ifs with h1
          · rw [MvPolynomial.coeff_X_mul']
            split_ifs with h2
            · set s : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + m
              set m₁ : Fin 2 →₀ ℕ := s - Finsupp.single (1 : Fin 2) 1
              set m₂ : Fin 2 →₀ ℕ := m₁ - Finsupp.single (1 : Fin 2) 1
              have hm_sum : m 0 + m 1 = d := by
                rw [← degree_fin2, hm_deg]
              have hm1_pos : 1 ≤ m 1 := by
                have hsupp : s 1 ≠ 0 := Finsupp.mem_support_iff.mp h1
                have hm1_ne : m 1 ≠ 0 := by simpa [s] using hsupp
                omega
              have hm2_pos : 2 ≤ m 1 := by
                have hsupp2 : m₁ 1 ≠ 0 := Finsupp.mem_support_iff.mp h2
                have hm1_val : m₁ 1 = m 1 - 1 := by
                  simp [m₁, s]
                omega
              have hm2_deg : Finsupp.degree m₂ = d - 1 := by
                have hm2_0 : m₂ 0 = m 0 + 1 := by
                  simp [m₂, m₁, s, add_comm]
                have hm2_1 : m₂ 1 = m 1 - 2 := by
                  have : m₂ 1 = s 1 - (Finsupp.single (1 : Fin 2) 1) 1 -
                      (Finsupp.single (1 : Fin 2) 1) 1 := by
                    simp [m₂, m₁]
                  simp [s] at this
                  omega
                rw [degree_fin2, hm2_0, hm2_1]
                omega
              exact ih (d - 1) (by omega) (by omega) m₂ hm2_deg
            · rfl
          · rfl
        rw [hX1_sq, add_zero] at hsum_zero
        exact hsum_zero
    intro m hm
    exact hstrong (Finsupp.degree m) hm m rfl

/-- Given any injective envelope $p : R/P \to E$ of $R/P$ over $R = \mathbb{Q}[X_0, X_1]$,
there exists an injective $R$-linear map
$\varphi_{\underline{1}} : R/(\underline{x}^{\underline{1}}) \to (\mathrm{Fin}\ 1 \to E)$
whose component is annihilated by $P^{1 \cdot |\underline{1}|} = P^2$. -/
theorem exists_counterexample_initial_embedding
    {E : Type} [AddCommGroup E] [Module CounterexampleRing E]
    (p : (CounterexampleRing ⧸ counterexamplePrime) →ₗ[CounterexampleRing] E)
    (hp : TauCeti.IsInjectiveEnvelope p) :
    ∃ φ₁ : (CounterexampleRing ⧸ seqPowIdeal counterexampleSeq (onesVec 2)) →ₗ[CounterexampleRing]
        (Fin 1 → E),
      Function.Injective φ₁ ∧
      ∀ j : Fin 1,
        IdealAnnihilatesMap (counterexamplePrime ^ (1 * vecAbs (onesVec 2)))
          ((LinearMap.proj j).comp φ₁) := by
  have hEinj : Module.Injective CounterexampleRing E := hp.moduleInjective
  have hmul_inj :
      Function.Injective (seqPowMulMap stdRegularSeq (onesVec 2) (1 : Fin 2)) :=
    seqPowMulMap_injective isPermutableRegular_stdRegularSeq.toIsPermutableWeaklyRegular
      (onesVec 2) (1 : Fin 2)
  have hP_eq : seqPowIdeal stdRegularSeq (onesVec 2) = counterexamplePrime :=
    seqPowIdeal_stdRegularSeq_onesVec
  let eP : (CounterexampleRing ⧸ seqPowIdeal stdRegularSeq (onesVec 2)) ≃ₗ[CounterexampleRing]
      (CounterexampleRing ⧸ counterexamplePrime) :=
    Submodule.quotEquivOfEq _ _ hP_eq
  let eOnes :
      (CounterexampleRing ⧸ seqPowIdeal counterexampleSeq (onesVec 2)) ≃ₗ[CounterexampleRing]
        (CounterexampleRing ⧸ seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2))) :=
    Submodule.quotEquivOfEq _ _ seqPowIdeal_counterexampleSeq_onesVec_eq
  obtain ⟨g, hg⟩ :=
    Module.Injective.extension_property CounterexampleRing E _ _
      (seqPowMulMap stdRegularSeq (onesVec 2) (1 : Fin 2)) hmul_inj
      (p.comp eP.toLinearMap)
  let φ_single :
      (CounterexampleRing ⧸ seqPowIdeal counterexampleSeq (onesVec 2)) →ₗ[CounterexampleRing] E :=
    g.comp eOnes.toLinearMap
  have hφ_single_inj : Function.Injective φ_single := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eOnes u)
    have hv_ker :
        g (Ideal.Quotient.mk
          (seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2))) r) = 0 := by
      rw [hr]
      exact hu
    have hsmul :
        seqPowMulMap stdRegularSeq (onesVec 2) (1 : Fin 2)
          (Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2)) r) =
        (stdRegularSeq 1 : CounterexampleRing) •
          Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2))) r := by
      rw [seqPowMulMap_mk]
      exact Submodule.Quotient.mk_smul _ (stdRegularSeq 1) r
    have hpr :
        p (eP (Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2)) r)) = 0 := by
      have hg_r := LinearMap.congr_fun hg
        (Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2)) r)
      dsimp at hg_r
      rw [← hg_r, hsmul, map_smul, hv_ker, smul_zero]
    have hr_mem :
        Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2)) r = 0 :=
      eP.injective (hp.injective (by simpa using hpr))
    have hrep : replaceCoordOne (onesVec 2) (1 : Fin 2) = onesVec 2 := by
      rw [replaceCoordOne_eq_update (by simp)]
      ext i
      by_cases hi : i = 1
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    have hquot_zero :
        seqPowQuotMap stdRegularSeq (onesVec 2) (1 : Fin 2)
          (Ideal.Quotient.mk
            (seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2))) r) = 0 := by
      rw [seqPowQuotMap_mk, Ideal.Quotient.eq_zero_iff_mem, hrep]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hr_mem
    have hexact :=
      exact_seqPowMulMap_seqPowQuotMap (x := stdRegularSeq) (n' := onesVec 2) (i := 1)
        (by simp)
    rcases (hexact _).mp hquot_zero with ⟨q, hq⟩
    have hpq : p (eP q) = 0 := by
      have hg_q := LinearMap.congr_fun hg q
      dsimp at hg_q
      rw [← hg_q, hq, hv_ker]
    have hq_zero : q = 0 := eP.injective (hp.injective (by simpa using hpq))
    have hv_zero :
        Ideal.Quotient.mk (seqPowIdeal stdRegularSeq (onesVec 2 + basisVec (1 : Fin 2))) r = 0 := by
      rw [← hq, hq_zero, map_zero]
    exact eOnes.injective (hr.symm.trans hv_zero)
  refine ⟨LinearMap.pi (fun _ : Fin 1 ↦ φ_single), ?_, ?_⟩
  · intro u₁ u₂ hu
    exact hφ_single_inj (congrFun hu 0)
  · intro j
    rw [idealAnnihilatesMap_iff_forall_apply]
    intro a ha q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change a • φ_single (Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (onesVec 2)) r) = 0
    rw [← map_smul]
    have hmk :
        a • Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (onesVec 2)) r =
          Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (onesVec 2)) (a * r) :=
      (Submodule.Quotient.mk_smul (seqPowIdeal counterexampleSeq (onesVec 2)) a r).symm
    rw [hmk]
    have har : a * r ∈ seqPowIdeal counterexampleSeq (onesVec 2) :=
      Ideal.mul_mem_right r _ (counterexamplePrime_pow_two_le_seqPowIdeal_onesVec ha)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr har, map_zero]

private noncomputable def evalX0ZeroToPoly : CounterexampleRing →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![0, Polynomial.X]).toRingHom

private theorem coeff_three_X_pow_four_mul (q : Polynomial ℚ) :
    (Polynomial.X ^ 4 * q).coeff 3 = 0 := by
  have hpow :
      (Polynomial.X : Polynomial ℚ) ^ 4 * q =
        Polynomial.X * (Polynomial.X * (Polynomial.X * (Polynomial.X * q))) := by
    ring
  rw [hpow,
    Polynomial.coeff_X_mul (Polynomial.X * (Polynomial.X * (Polynomial.X * q))) 2,
    Polynomial.coeff_X_mul (Polynomial.X * (Polynomial.X * q)) 1,
    Polynomial.coeff_X_mul (Polynomial.X * q) 0,
    Polynomial.coeff_X_mul_zero]

/-- For $\underline{n} = (1, 2)$, the monomial $X_1^3$ belongs to
$P^{1 \cdot |\underline{n}|} = P^3$. -/
theorem X1_pow_three_mem_counterexamplePrime_pow :
    (MvPolynomial.X 1 ^ 3 : CounterexampleRing) ∈
      counterexamplePrime ^ (1 * vecAbs (![1, 2] : Fin 2 → ℕ)) := by
  have habs : 1 * vecAbs (![1, 2] : Fin 2 → ℕ) = 3 := by
    simp [vecAbs_def, Fin.sum_univ_two]
  have hX1 : (MvPolynomial.X 1 : CounterexampleRing) ∈ counterexamplePrime :=
    Ideal.subset_span ⟨1, rfl⟩
  rw [habs]
  exact Ideal.pow_mem_pow hX1 3

/-- For $\underline{n} = (1, 2)$, the monomial $X_1^3$ does not belong to
$(\underline{x}^{\underline{n}}) = (X_0, (X_0 + X_1^2)^2)$. -/
theorem X1_pow_three_notMem_seqPowIdeal_one_two :
    (MvPolynomial.X 1 ^ 3 : CounterexampleRing) ∉
      seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ) := by
  intro hmem
  have hle :
      seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ) ≤
        Ideal.comap evalX0ZeroToPoly (Ideal.span {(Polynomial.X ^ 4 : Polynomial ℚ)}) := by
    rw [seqPowIdeal_eq_span_range, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change evalX0ZeroToPoly (seqPow counterexampleSeq (![1, 2] : Fin 2 → ℕ) i) ∈
      Ideal.span {(Polynomial.X ^ 4 : Polynomial ℚ)}
    rcases fin_two_cases i with rfl | rfl
    · simp [evalX0ZeroToPoly]
    · have heval :
          evalX0ZeroToPoly (seqPow counterexampleSeq (![1, 2] : Fin 2 → ℕ) 1) =
            (Polynomial.X : Polynomial ℚ) ^ 4 := by
        simp [evalX0ZeroToPoly]
        ring
      rw [heval]
      exact Ideal.mem_span_singleton_self _
  have hmem_span :
      evalX0ZeroToPoly (MvPolynomial.X 1 ^ 3) ∈
        Ideal.span {(Polynomial.X ^ 4 : Polynomial ℚ)} :=
    hle hmem
  rcases Ideal.mem_span_singleton.mp hmem_span with ⟨q, hq⟩
  have heval_X1 :
      evalX0ZeroToPoly (MvPolynomial.X 1 ^ 3) = (Polynomial.X : Polynomial ℚ) ^ 3 := by
    simp [evalX0ZeroToPoly]
  rw [heval_X1] at hq
  have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff 3) hq
  rw [coeff_three_X_pow_four_mul] at hcoeff
  have hcoeff_lhs : ((Polynomial.X : Polynomial ℚ) ^ 3).coeff 3 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hcoeff_lhs] at hcoeff
  exact one_ne_zero hcoeff

/-- **Disproof of Theorem 2.2 (,
`Main.tex:206-217`)**:
It is not true that for every commutative Noetherian ring $R$, every permutable regular sequence
$x_1, \dots, x_t$ of length $t \ge 2$ in $R$, every finite list $\Lambda$ of prime ideals of $R$
with injective envelopes $E_R(R/P)$, every injection
$\varphi_{\underline{1}} : R/(\underline{x}) \to \bigoplus_{P \in \Lambda} E_R(R/P)$, and every
$C \ge 1$ such that $P^{C|\underline{1}|}$ annihilates the $P$-component of
$\varphi_{\underline{1}}$ and $(x_i) \cap P^{h+C} \subseteq x_i P^h$ for all $i, h, P$, there
exists for every $\underline{n} \in \mathbb{N}_{\ge 1}^{\oplus t}$ an injection
$\varphi_{\underline{n}} : R/(\underline{x}^{\underline{n}}) \to \bigoplus E_R(R/P)$ into a
finite direct sum of copies of $E_R(R/P)$ ($P \in \Lambda$) whose $E_R(R/P)$-components are each
annihilated by $P^{C|\underline{n}|}$. -/
theorem not_embedding_regular_sequences_into_injective_modules :
    ¬ (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
        (t : ℕ), 2 ≤ t → ∀ (x : Fin t → R),
        IsPermutableRegular x →
        RingTheory.Sequence.IsRegular R (List.ofFn x) →
        ∀ (k : ℕ) (Λ : Fin k → Ideal R), (∀ j : Fin k, (Λ j).IsPrime) →
        ∀ (E : Fin k → Type) [∀ j, AddCommGroup (E j)] [∀ j, Module R (E j)]
          (p : ∀ j : Fin k, (R ⧸ Λ j) →ₗ[R] E j),
        (∀ j : Fin k, TauCeti.IsInjectiveEnvelope (p j)) →
        ∀ (φ₁ : (R ⧸ seqPowIdeal x (onesVec t)) →ₗ[R] ∀ j : Fin k, E j),
        Function.Injective φ₁ →
        ∀ (C : ℕ), 1 ≤ C →
        (∀ j : Fin k,
          IdealAnnihilatesMap (Λ j ^ (C * vecAbs (onesVec t))) ((LinearMap.proj j).comp φ₁)) →
        (∀ (i : Fin t) (j : Fin k) (h : ℕ),
          Ideal.span {x i} ⊓ Λ j ^ (h + C) ≤ Ideal.span {x i} * Λ j ^ h) →
        ∀ (n : Fin t → ℕ), (∀ i : Fin t, 1 ≤ n i) →
        ∃ (m : ℕ) (φ_n : (R ⧸ seqPowIdeal x n) →ₗ[R] Fin m → ∀ j : Fin k, E j),
          Function.Injective φ_n ∧
          ∀ (l : Fin m) (j : Fin k),
            IdealAnnihilatesMap (Λ j ^ (C * vecAbs n))
              ((LinearMap.proj j).comp ((LinearMap.proj l).comp φ_n))) := by
  intro hThm
  obtain ⟨E, instAdd, instMod, p, hp⟩ :=
    TauCeti.exists_isInjectiveEnvelope.{0} CounterexampleRing
      (CounterexampleRing ⧸ counterexamplePrime)
  obtain ⟨φ₁, hφ₁_inj, hφ₁_ann⟩ := exists_counterexample_initial_embedding p hp
  have hn_pos : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i <;> decide
  obtain ⟨m, φ_n, hφ_n_inj, hφ_n_ann⟩ :=
    @hThm CounterexampleRing _ inferInstance
      2 le_rfl counterexampleSeq isPermutableRegular_counterexampleSeq isRegular_counterexampleSeq
      1 (fun _ ↦ counterexamplePrime) (fun _ ↦ counterexamplePrime_isPrime)
      (fun _ ↦ E) (fun _ ↦ instAdd) (fun _ ↦ instMod)
      (fun _ ↦ p) (fun _ ↦ hp)
      φ₁ hφ₁_inj
      1 le_rfl hφ₁_ann (fun i _ h ↦ counterexampleSeq_artinRees i h)
      (![1, 2] : Fin 2 → ℕ) hn_pos
  have hX1_ann :
      φ_n (Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ))
        (MvPolynomial.X 1 ^ 3)) = 0 := by
    ext l j
    have hann :=
      idealAnnihilatesMap_iff_forall_apply.mp (hφ_n_ann l j)
        (MvPolynomial.X 1 ^ 3) X1_pow_three_mem_counterexamplePrime_pow
        (Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ)) 1)
    rw [← map_smul] at hann
    have hmk :
        (MvPolynomial.X 1 ^ 3 : CounterexampleRing) •
            Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ)) 1 =
          Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ))
            (MvPolynomial.X 1 ^ 3) := by
      have h1 := (Submodule.Quotient.mk_smul (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ))
        (MvPolynomial.X 1 ^ 3 : CounterexampleRing) (1 : CounterexampleRing)).symm
      simpa [smul_eq_mul] using h1
    rw [hmk] at hann
    exact hann
  have hmk_zero :
      Ideal.Quotient.mk (seqPowIdeal counterexampleSeq (![1, 2] : Fin 2 → ℕ))
        (MvPolynomial.X 1 ^ 3) = 0 :=
    hφ_n_inj (by rw [hX1_ann, map_zero])
  exact X1_pow_three_notMem_seqPowIdeal_one_two
    (Ideal.Quotient.eq_zero_iff_mem.mp hmk_zero)

/-- **Joint non-vacuity of the hypotheses of Theorem 2.2 (`Main.tex:206-217`)**:
There exist a commutative Noetherian ring $R = \mathbb{Q}[X_0, X_1]$, a permutable regular
sequence $\underline{x}$ of length $t = 2$, a prime ideal $P$, an injective envelope
$p : R/P \to E$, an injective $R$-linear embedding
$\varphi_{\underline{1}} : R/(\underline{x}^{\underline{1}}) \to (\mathrm{Fin}\ 1 \to E)$, a
constant $C = 1$, and a multi-index $\underline{n} = (1, 2) \in \mathbb{N}_{\ge 1}^{\oplus 2}$
satisfying all hypotheses of Theorem 2.2 simultaneously. -/
theorem embedding_regular_sequences_hypotheses_nonvacuous :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R)
      (t : ℕ) (x : Fin t → R)
      (_ : IsPermutableRegular x)
      (_ : RingTheory.Sequence.IsRegular R (List.ofFn x))
      (k : ℕ) (Λ : Fin k → Ideal R) (_ : ∀ j : Fin k, (Λ j).IsPrime)
      (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module R (E j))
      (p : ∀ j : Fin k, (R ⧸ Λ j) →ₗ[R] E j)
      (_ : ∀ j : Fin k, TauCeti.IsInjectiveEnvelope (p j))
      (φ₁ : (R ⧸ seqPowIdeal x (onesVec t)) →ₗ[R] ∀ j : Fin k, E j)
      (_ : Function.Injective φ₁)
      (C : ℕ)
      (_ : ∀ j : Fin k,
        IdealAnnihilatesMap (Λ j ^ (C * vecAbs (onesVec t))) ((LinearMap.proj j).comp φ₁))
      (_ : ∀ (i : Fin t) (j : Fin k) (h : ℕ),
        Ideal.span {x i} ⊓ Λ j ^ (h + C) ≤ Ideal.span {x i} * Λ j ^ h)
      (n : Fin t → ℕ),
      1 ≤ C ∧ (∀ i : Fin t, 1 ≤ n i) ∧ 2 ≤ t := by
  obtain ⟨E, instAdd, instMod, p, hp⟩ :=
    TauCeti.exists_isInjectiveEnvelope.{0} CounterexampleRing
      (CounterexampleRing ⧸ counterexamplePrime)
  obtain ⟨φ₁, hφ₁_inj, hφ₁_ann⟩ := exists_counterexample_initial_embedding p hp
  refine ⟨CounterexampleRing, inferInstance, inferInstance,
    2, counterexampleSeq, isPermutableRegular_counterexampleSeq, isRegular_counterexampleSeq,
    1, fun _ ↦ counterexamplePrime, fun _ ↦ counterexamplePrime_isPrime,
    fun _ ↦ E, fun _ ↦ instAdd, fun _ ↦ instMod,
    fun _ ↦ p, fun _ ↦ hp,
    φ₁, hφ₁_inj,
    1, hφ₁_ann, fun i _ h ↦ counterexampleSeq_artinRees i h,
    (![1, 2] : Fin 2 → ℕ), le_rfl, ?_, le_rfl⟩
  intro i
  fin_cases i <;> decide

end Papers.arxiv_2301_02285
