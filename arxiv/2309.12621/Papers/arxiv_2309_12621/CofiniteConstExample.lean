module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.MaximalQuotient.QuotientRing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Papers.arxiv_2309_12621.QuotientEndomorphism

import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flat Non-Projective Counterexample over $\prod_{n=1}^\infty \mathbb{Z}_2$ (Example 4.7)

This module formalizes Example 4.7 (`lines 602–631`) of Gangyong Lee, *The rational hull of
modules* (`arXiv:2309.12621`), showing that over $Q = \prod_{n \in \mathbb{N}} \mathbb{Z}_2$ and
its eventually-constant subring $R \le Q$, the quotient $M = Q / I$ by
$I = \{(a_n) \in Q \mid a_n = 0 \text{ eventually}\}$ is a flat non-projective right $Q$-module
for which $R$ is not $M_R$-dense in $Q_R$ and $\mathrm{End}_Q(M) \subsetneq \mathrm{End}_R(M)$.

## Main declarations

- `finsuppZModTwoIdeal`, `mem_finsuppZModTwoIdeal_iff`, `instModuleCofiniteConstOpQuotient`.
- `flat_quotient_finsuppZModTwoIdeal`, `not_projective_quotient_finsuppZModTwoIdeal`.
- `interleaveEndR`, `not_surjective_endQToEndR_quotient`, `not_isRelDense_cofiniteConst_quotient`.

## Source correspondence

- `main.tex`, Section 4 part 1 (Example 4.7, lines 602–631):
  `finsuppZModTwoIdeal`, `flat_quotient_finsuppZModTwoIdeal`,
  `not_projective_quotient_finsuppZModTwoIdeal`, `interleaveEndR`,
  `not_surjective_endQToEndR_quotient`, `not_isRelDense_cofiniteConst_quotient`.

## Formalization notes

- At `main.tex` line 629, the paper writes $(1 + I)r = 0 + I$ for all $r \in R \setminus \{1\}$;
  the actual condition is $(1 + I)r = 0 + I$ iff $r \in I$ (eventually $0$), while for all
  $r \in R \setminus I$ (eventually $1$) the product $qr$ still fails to be eventually constant
  for $q = (0, 1, 0, 1, \dots)$. `not_isRelDense_cofiniteConst_quotient` proves the full
  non-density claim directly (see `Papers/arxiv_2309_12621/README.md`).
-/

public section

namespace Papers.arxiv_2309_12621

open PaperLib

/-! ### Example 4.7: Flat Non-Projective Counterexample over $\prod_{n=1}^\infty \mathbb{Z}_2$ -/

section Example4_7

/-- The ideal $I = \{(a_n) \in \prod_{n \in \mathbb{N}} \mathbb{Z}_2 \mid a_n = 0 \text{
eventually}\}$ inside $Q = \mathbb{N} \to \mathbb{Z}_2$. -/
@[expose] def finsuppZModTwoIdeal : Ideal (ℕ → ZMod 2) where
  carrier := {a : ℕ → ZMod 2 | {k : ℕ | a k ≠ 0}.Finite}
  add_mem' {a b} ha hb := (ha.union hb).subset fun k hk ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, Set.mem_ofPred_eq, not_not] at hnot
    exact hk (by simp [Pi.add_apply, hnot.1, hnot.2])
  zero_mem' := by simp
  smul_mem' c {a} ha := ha.subset fun k hk ↦ fun ha0 ↦ hk (by simp [smul_eq_mul, ha0])

@[simp]
theorem mem_finsuppZModTwoIdeal_iff {a : ℕ → ZMod 2} :
    a ∈ finsuppZModTwoIdeal ↔ {k : ℕ | a k ≠ 0}.Finite := Iff.rfl

private theorem finsuppZModTwoIdeal_le_cofiniteConst :
    (finsuppZModTwoIdeal : Set (ℕ → ZMod 2)) ⊆ Ring.cofiniteConstSubring ℕ :=
  fun _ ha ↦ ⟨0, ha⟩

/-- Right `(Ring.cofiniteConstSubring ℕ)`-module structure on
`(ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal`. -/
scoped instance instModuleCofiniteConstOpQuotient :
    Module (Ring.cofiniteConstSubring ℕ)ᵐᵒᵖ ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal) :=
  Module.compHom _ (Ring.cofiniteConstSubring ℕ).subtype.op

private theorem op_smul_quotient_eq (a q : ℕ → ZMod 2) :
    MulOpposite.op q • (finsuppZModTwoIdeal.mkQ a) = finsuppZModTwoIdeal.mkQ (a * q) := by
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  rfl

/-- **Example 4.7 (flatness)**: $M = Q / I$ is a flat right $Q$-module over
$Q = \prod_{n \in \mathbb{N}} \mathbb{Z}_2$. -/
theorem flat_quotient_finsuppZModTwoIdeal :
    Module.Flat (ℕ → ZMod 2)ᵐᵒᵖ ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal) := by
  classical
  let Q := ℕ → ZMod 2
  let M := Q ⧸ finsuppZModTwoIdeal
  refine Module.Flat.of_forall_exists_factorization fun {l} {f} {x} hxf ↦ ?_
  let q : Fin l → Q := fun i ↦ (x (Finsupp.single i 1)).out
  have hxq : ∀ i : Fin l, finsuppZModTwoIdeal.mkQ (q i) = x (Finsupp.single i 1) :=
    fun i ↦ Quotient.out_eq _
  let s : Q := ∑ i : Fin l, q i * (f i).unop
  have hs_mem : s ∈ finsuppZModTwoIdeal := by
    have hx_sum : x f = finsuppZModTwoIdeal.mkQ s := by
      have hf_eq : f = ∑ i : Fin l, (f i) • Finsupp.single i (1 : Qᵐᵒᵖ) := by
        ext j
        rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hf_eq, map_sum]
      have hterm : ∀ i : Fin l, x ((f i) • Finsupp.single i (1 : Qᵐᵒᵖ)) =
          finsuppZModTwoIdeal.mkQ (q i * (f i).unop) := fun i ↦ by
        rw [map_smul, ← hxq i, ← MulOpposite.op_unop (f i), op_smul_quotient_eq,
          MulOpposite.unop_op]
      simp_rw [hterm, ← map_sum]
      rfl
    rw [hxf] at hx_sum
    exact (Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal).mp hx_sum.symm
  let u : Q := fun n ↦ if s n = 0 then 1 else 0
  have hus : u * s = 0 := funext fun n ↦ by
    change (if s n = 0 then (1 : ZMod 2) else 0) * s n = 0
    by_cases hsn : s n = 0 <;> simp [hsn]
  have h1u : 1 - u ∈ finsuppZModTwoIdeal := hs_mem.subset fun n hn ↦ by
    by_cases hsn : s n = 0
    · exfalso; apply hn
      change (1 : ZMod 2) - (if s n = 0 then 1 else 0) = 0
      simp [hsn]
    · exact hsn
  let y : (Fin 1 →₀ Qᵐᵒᵖ) →ₗ[Qᵐᵒᵖ] M :=
    { toFun := fun h ↦ h 0 • finsuppZModTwoIdeal.mkQ 1
      map_add' := fun h₁ h₂ ↦ by simp only [Finsupp.add_apply, add_smul]
      map_smul' := fun r h ↦ by simp only [RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_smul] }
  let a : (Fin l →₀ Qᵐᵒᵖ) →ₗ[Qᵐᵒᵖ] (Fin 1 →₀ Qᵐᵒᵖ) :=
    { toFun := fun g ↦ Finsupp.single 0 (∑ i : Fin l, g i * MulOpposite.op (q i))
      map_add' := fun g₁ g₂ ↦ by
        simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib, Finsupp.single_add]
      map_smul' := fun r g ↦ by
        simp only [RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
          Finsupp.smul_single] }
  let b : (Fin 1 →₀ Qᵐᵒᵖ) →ₗ[Qᵐᵒᵖ] (Fin 1 →₀ Qᵐᵒᵖ) :=
    { toFun := fun h ↦ Finsupp.single 0 (h 0 * MulOpposite.op u)
      map_add' := fun h₁ h₂ ↦ by simp only [Finsupp.add_apply, add_mul, Finsupp.single_add]
      map_smul' := fun r h ↦ by
        simp only [RingHom.id_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc,
          Finsupp.smul_single] }
  have hxya : x = y ∘ₗ a := LinearMap.ext fun g ↦ by
    have hg_eq : g = ∑ i : Fin l, g i • Finsupp.single i (1 : Qᵐᵒᵖ) := by
      ext j; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hg_eq, map_sum]
    change ∑ i : Fin l, x (g i • Finsupp.single i (1 : Qᵐᵒᵖ)) =
      (Finsupp.single 0 (∑ i : Fin l, g i * MulOpposite.op (q i))) 0 • finsuppZModTwoIdeal.mkQ 1
    rw [Finsupp.single_eq_same, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← hxq i, mul_smul, op_smul_quotient_eq, one_mul]
  have hyb : y = y ∘ₗ b := LinearMap.ext fun h ↦ by
    change h 0 • finsuppZModTwoIdeal.mkQ 1 =
      (Finsupp.single 0 (h 0 * MulOpposite.op u)) 0 • finsuppZModTwoIdeal.mkQ 1
    rw [Finsupp.single_eq_same, mul_smul, op_smul_quotient_eq, one_mul]
    congr 1; symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← neg_sub (1 : Q)]
    exact finsuppZModTwoIdeal.neg_mem h1u
  refine ⟨1, b ∘ₗ a, y, by conv_lhs => rw [hxya, hyb, LinearMap.comp_assoc], ?_⟩
  refine Finsupp.ext fun j ↦ ?_
  fin_cases j
  change (Finsupp.single 0 ((Finsupp.single 0 (∑ i : Fin l,
      f i * MulOpposite.op (q i))) 0 * MulOpposite.op u)) 0 = 0
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
  have hsum : (∑ i : Fin l, f i * MulOpposite.op (q i)) * MulOpposite.op u =
      MulOpposite.op (u * s) := by
    dsimp only [s]
    change _ = MulOpposite.opAddEquiv (u * ∑ i : Fin l, q i * MulOpposite.unop (f i))
    rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (f i * MulOpposite.op (q i)) * MulOpposite.op u =
      MulOpposite.op (u * (q i * MulOpposite.unop (f i)))
    conv_lhs => rw [← MulOpposite.op_unop (f i), ← MulOpposite.op_mul, ← MulOpposite.op_mul]
  rw [hsum, hus, MulOpposite.op_zero]

/-- **Example 4.7 (non-projectivity)**: $M = Q / I$ is not a projective right $Q$-module. -/
theorem not_projective_quotient_finsuppZModTwoIdeal :
    ¬ Module.Projective (ℕ → ZMod 2)ᵐᵒᵖ ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal) := by
  classical
  intro hproj
  let Q := ℕ → ZMod 2
  let M := Q ⧸ finsuppZModTwoIdeal
  let π : Q →ₗ[Qᵐᵒᵖ] M :=
    { toFun := finsuppZModTwoIdeal.mkQ
      map_add' := finsuppZModTwoIdeal.mkQ.map_add
      map_smul' := fun r a ↦ by
        obtain ⟨q, rfl⟩ := MulOpposite.op_surjective r; exact (op_smul_quotient_eq a q).symm }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id
    finsuppZModTwoIdeal.mkQ_surjective
  let e : Q := s (finsuppZModTwoIdeal.mkQ 1)
  have he_cofin : {k : ℕ | e k ≠ 1}.Finite := by
    have hdiff : 1 - e ∈ finsuppZModTwoIdeal := by
      rw [← Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal]
      change finsuppZModTwoIdeal.mkQ (1 - e) = 0
      have hπe : finsuppZModTwoIdeal.mkQ e = finsuppZModTwoIdeal.mkQ 1 :=
        LinearMap.congr_fun hs (finsuppZModTwoIdeal.mkQ 1)
      rw [map_sub, hπe, sub_self]
    exact hdiff.subset fun k hk ↦ by
      by_cases hek : e k = 1
      · exact (hk hek).elim
      · intro h0
        change (1 : ZMod 2) - e k = 0 at h0; rw [sub_eq_zero] at h0; exact hek h0.symm
  have he_zero : ∀ n : ℕ, e n = 0 := fun n ↦ by
    let δ : Q := Pi.single (M := fun _ : ℕ ↦ ZMod 2) n 1
    have hδ_mem : δ ∈ finsuppZModTwoIdeal := (Set.finite_singleton n).subset fun k hk ↦ by
      by_contra hkn
      exact hk (by simp [δ, show k ≠ n from fun h ↦ hkn (Set.mem_singleton_iff.mpr h)])
    have hmk0 : finsuppZModTwoIdeal.mkQ δ = 0 :=
      (Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal).mpr hδ_mem
    have hsmul : MulOpposite.op δ • e = 0 := by
      have h1 := s.map_smul (MulOpposite.op δ) (finsuppZModTwoIdeal.mkQ 1)
      rw [op_smul_quotient_eq, one_mul, hmk0, map_zero] at h1; exact h1.symm
    have hn0 : e n * δ n = 0 := congr_fun hsmul n
    simpa [δ] using hn0
  have huniv : ({k : ℕ | e k ≠ 1} : Set ℕ) = Set.univ := by ext k; simp [he_zero k]
  exact Set.infinite_univ (huniv ▸ he_cofin)

private def interleaveEven (a : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  if Even n then a (n / 2) else 0

private lemma interleaveEven_add (a b : ℕ → ZMod 2) :
    interleaveEven (a + b) = interleaveEven a + interleaveEven b := by
  ext n; by_cases hn : Even n <;> simp [interleaveEven, hn]

private lemma interleaveEven_mem_ideal {a : ℕ → ZMod 2} (ha : a ∈ finsuppZModTwoIdeal) :
    interleaveEven a ∈ finsuppZModTwoIdeal := by
  refine (ha.image (2 * ·)).subset fun n hn ↦ ?_
  by_cases he : Even n
  · obtain ⟨k, rfl⟩ := he; refine ⟨k, fun hk0 ↦ hn ?_, by ring⟩
    have hdiv : (k + k) / 2 = k := by omega
    simp [interleaveEven, hdiv, hk0]
  · exfalso; apply hn; simp [interleaveEven, he]

/-- **Example 4.7 (interleaving endomorphism)**: the map
$f[(a_0, a_1, \dots) + I] = (a_0, 0, a_1, 0, \dots) + I$ is a right $R$-linear endomorphism of
$M = Q / I$ over $R = \{(a_n) \in Q \mid a_n \text{ is eventually constant}\}$. -/
def interleaveEndR :
    Module.End (Ring.cofiniteConstSubring ℕ)ᵐᵒᵖ ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal) where
  toFun := QuotientAddGroup.lift finsuppZModTwoIdeal.toAddSubgroup
    (finsuppZModTwoIdeal.mkQ.toAddMonoidHom.comp
      { toFun := interleaveEven
        map_zero' := by ext n; simp [interleaveEven]
        map_add' := interleaveEven_add })
    (fun a ha ↦ (Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal).mpr
      (interleaveEven_mem_ideal ha))
  map_add' x y := map_add _ x y
  map_smul' r x := by
    obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r
    obtain ⟨a, rfl⟩ := finsuppZModTwoIdeal.mkQ_surjective x
    rcases s.2 with ⟨c, hc⟩; obtain ⟨N, hN⟩ := hc.bddAbove
    have hev : ∀ k ≥ N + 1, s.1 k = c := fun k hk ↦ by
      by_contra hne; have := hN hne; omega
    change finsuppZModTwoIdeal.mkQ (interleaveEven (MulOpposite.op s.1 • a)) =
      MulOpposite.op s • finsuppZModTwoIdeal.mkQ (interleaveEven a)
    have hsmul1 : MulOpposite.op s.1 • a = a * s.1 :=
      MulOpposite.smul_eq_mul_unop (MulOpposite.op s.1) a
    have hsmul2 : MulOpposite.op s • finsuppZModTwoIdeal.mkQ (interleaveEven a) =
        finsuppZModTwoIdeal.mkQ (interleaveEven a * s.1) := by
      change MulOpposite.op s.1 • finsuppZModTwoIdeal.mkQ (interleaveEven a) = _
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop]; rfl
    rw [hsmul1, hsmul2, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine (Set.finite_lt_nat (2 * (N + 1))).subset fun n hn ↦ ?_
    by_contra hlt; rw [Set.mem_ofPred_eq, not_lt] at hlt; apply hn
    by_cases he : Even n
    · have hhalf : n / 2 ≥ N + 1 := by omega
      simp [interleaveEven, Pi.sub_apply, Pi.mul_apply, he, hev (n / 2) hhalf, hev n (by omega)]
    · simp [interleaveEven, Pi.sub_apply, Pi.mul_apply, he]

/-- **Example 4.7 ($\mathrm{End}_Q(M) \subsetneq \mathrm{End}_R(M)$)**: `interleaveEndR` is not
right $Q$-linear, so the canonical ring embedding
$\mathrm{End}_Q(M) \hookrightarrow \mathrm{End}_R(M)$ is not surjective. -/
theorem not_surjective_endQToEndR_quotient :
    ¬ Function.Surjective
      (fun φ : Module.End (ℕ → ZMod 2)ᵐᵒᵖ ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal) ↦
        ({ toFun := φ
           map_add' := φ.map_add
           map_smul' := fun r x ↦ φ.map_smul (MulOpposite.op r.unop.1) x } :
          Module.End (Ring.cofiniteConstSubring ℕ)ᵐᵒᵖ
            ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal))) := by
  intro hsurj; obtain ⟨φ, hφ⟩ := hsurj interleaveEndR
  let q : ℕ → ZMod 2 := fun n ↦ if Even n then 0 else 1
  have hqq : q * q = q := funext fun n ↦ by by_cases hn : Even n <;> simp [q, Pi.mul_apply, hn]
  have h1 : φ (MulOpposite.op q • finsuppZModTwoIdeal.mkQ q) =
      MulOpposite.op q • φ (finsuppZModTwoIdeal.mkQ q) := φ.map_smul _ _
  have hφ_eq : ∀ x, φ x = interleaveEndR x := LinearMap.congr_fun hφ
  rw [op_smul_quotient_eq, hqq, hφ_eq] at h1
  have hrhs : MulOpposite.op q • interleaveEndR (finsuppZModTwoIdeal.mkQ q) = 0 := by
    change MulOpposite.op q • finsuppZModTwoIdeal.mkQ (interleaveEven q) = 0
    rw [op_smul_quotient_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hzero : interleaveEven q * q = 0 := funext fun n ↦ by
      by_cases hn : Even n <;> simp [interleaveEven, q, Pi.mul_apply, hn]
    rw [hzero]; exact finsuppZModTwoIdeal.zero_mem
  rw [hrhs] at h1
  have hlhs_ne : interleaveEndR (finsuppZModTwoIdeal.mkQ q) ≠ 0 := by
    change finsuppZModTwoIdeal.mkQ (interleaveEven q) ≠ 0; intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal,
      mem_finsuppZModTwoIdeal_iff] at h0
    obtain ⟨N, hN⟩ := h0.bddAbove
    have hmem : 4 * N + 2 ∈ {k : ℕ | interleaveEven q k ≠ 0} := by
      have he1 : Even (4 * N + 2) := ⟨2 * N + 1, by omega⟩
      have hdiv : (4 * N + 2) / 2 = 2 * N + 1 := by omega
      simp [interleaveEven, q, he1, hdiv]
    exact absurd (hN hmem) (by omega)
  exact hlhs_ne h1

/-- **Example 4.7 (failure of relative density)**: $R = \{(a_n) \in Q \mid a_n \text{ is eventually
constant}\}$ is not $M_R$-dense in $Q_R$ for $M = Q / I$. -/
theorem not_isRelDense_cofiniteConst_quotient :
    ¬ @Submodule.IsRelDense ((ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal)
        (Ring.cofiniteConstSubring ℕ)ᵐᵒᵖ (ℕ → ZMod 2) _ _
        (Ring.cofiniteConstSubring ℕ).subtype.rightModule _ _
        (Ring.cofiniteConstSubring ℕ).subtype.rightRangeSubmodule := by
  let _ : Module (Ring.cofiniteConstSubring ℕ)ᵐᵒᵖ (ℕ → ZMod 2) :=
    (Ring.cofiniteConstSubring ℕ).subtype.rightModule
  rw [Submodule.isRelDense_iff]; push Not
  let q : ℕ → ZMod 2 := fun n ↦ if Even n then 0 else 1
  let m : (ℕ → ZMod 2) ⧸ finsuppZModTwoIdeal := finsuppZModTwoIdeal.mkQ 1
  have hm0 : m ≠ 0 := by
    intro h0; dsimp only [m] at h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero finsuppZModTwoIdeal,
      mem_finsuppZModTwoIdeal_iff] at h0
    have huniv : ({k : ℕ | (1 : ℕ → ZMod 2) k ≠ 0} : Set ℕ) = Set.univ := by ext k; simp
    exact Set.infinite_univ (huniv ▸ h0)
  refine ⟨q, m, hm0, fun r hqr ↦ ?_⟩
  obtain ⟨s, rfl⟩ := MulOpposite.op_surjective r; by_contra hm_ne
  have hs_not_I : s.1 ∉ finsuppZModTwoIdeal := fun hsI ↦ hm_ne <| by
    have hsmul : MulOpposite.op s • m = finsuppZModTwoIdeal.mkQ s.1 := by
      change MulOpposite.op s.1 • finsuppZModTwoIdeal.mkQ (1 : ℕ → ZMod 2) = _
      rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, one_mul]; rfl
    rw [hsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hsI
  rcases s.2 with ⟨c, hc⟩
  have hc1 : c = 1 := by
    by_contra hc1
    have hc0 : c = 0 := (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) c hc1
    exact hs_not_I (mem_finsuppZModTwoIdeal_iff.mpr (hc0 ▸ hc))
  subst hc1; obtain ⟨N, hN⟩ := hc.bddAbove
  have hev1 : ∀ k ≥ N + 1, s.1 k = 1 := fun k hk ↦ by by_contra hne; have := hN hne; omega
  obtain ⟨⟨u, c₀, hu⟩, hqu⟩ := hqr
  have hqu' : u = q * s.1 := hqu
  rw [hqu'] at hu; obtain ⟨M, hM⟩ := hu.bddAbove
  let k_even := 2 * (max N M + 1)
  let k_odd := 2 * (max N M + 1) + 1
  have hev_even : (q * s.1) k_even = 0 := by
    have he : Even k_even := ⟨max N M + 1, by omega⟩; simp [q, Pi.mul_apply, he]
  have hev_odd : (q * s.1) k_odd = 1 := by
    have ho : ¬ Even k_odd := fun ⟨t, ht⟩ ↦ by omega
    simp [q, Pi.mul_apply, ho, hev1 k_odd (by omega)]
  by_cases hc₀ : c₀ = 0
  · subst hc₀; exact absurd (hM (show (q * s.1) k_odd ≠ 0 by simp [hev_odd])) (by omega)
  · exact absurd (hM (show (q * s.1) k_even ≠ c₀ by simp [hev_even, Ne.symm hc₀])) (by omega)

end Example4_7

end Papers.arxiv_2309_12621
