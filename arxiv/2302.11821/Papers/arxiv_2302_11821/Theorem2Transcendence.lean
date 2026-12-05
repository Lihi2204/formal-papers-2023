module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11821.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.NhdsWithin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Transcendence & Local Constancy Machinery for Theorem 2 (`arXiv:2302.11821`)

This module supplies the algebraic-independence pigeonhole and symbolic rational-function
execution machinery supporting the refutation of Theorem 2 (`main.tex:464-465`) in
`Theorem2Refutation.lean`.

## Main results

* `exists_algebraicIndependent_strictMono_Ioo`: existence of `n` strictly increasing
  algebraically independent real numbers in `(0, 1)`.
* `exists_transcendental_over_adjoin_of_lt`: if `c < n` and `xs : Fin n → ℝ` is algebraically
  independent over `ℚ`, then for any `z : Fin c → ℝ` some `xs i` is transcendental over
  `Algebra.adjoin ℚ (Set.range z)`.
* `executes_realAlgebraicFloor_locally_constant`: any halting execution of
  `realAlgebraicFloorModel` at a transcendental query coordinate `x` returns the same word
  output on an open neighborhood of `x`.
-/

public section

namespace Papers.arxiv_2302_11821

open Cslib.GenericRAM Polynomial

/-! ### Existence of strictly increasing algebraically independent reals in `(0, 1)` -/

private theorem countable_polynomial {α : Type*} [Semiring α] [Countable α] :
    Countable (Polynomial α) := by
  have hinj : Function.Injective (fun p : Polynomial α ↦
      List.ofFn (fun i : Fin (p.natDegree + 1) ↦ p.coeff i.1)) := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l ↦ l[k]?) h
      simp only [List.getElem?_ofFn, hk, hk', ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact hinj.countable

private theorem countable_mvPolynomial_fin (n : ℕ) :
    Countable (MvPolynomial (Fin n) ℚ) := by
  induction n with
  | zero =>
    exact (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).injective.countable
  | succ n ih =>
    have : Countable (MvPolynomial (Fin n) ℚ) := ih
    have : Countable (Polynomial (MvPolynomial (Fin n) ℚ)) := countable_polynomial
    exact (MvPolynomial.finSuccEquiv ℚ n).injective.countable

private theorem countable_adjoin_range_fin {n : ℕ} (xs : Fin n → ℝ) :
    Countable (Algebra.adjoin ℚ (Set.range xs)) := by
  have : Countable (MvPolynomial (Fin n) ℚ) := countable_mvPolynomial_fin n
  have hsurj : Function.Surjective
      (fun p : MvPolynomial (Fin n) ℚ ↦
        (⟨MvPolynomial.aeval xs p, by
          rw [Algebra.adjoin_range_eq_range_aeval]
          exact ⟨p, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range xs))) := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, rfl⟩
  exact hsurj.countable

private theorem exists_transcendental_in_Ioo {n : ℕ} (xs : Fin n → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y ∈ Set.Ioo a b,
      ∀ p : Polynomial (Algebra.adjoin ℚ (Set.range xs)), p ≠ 0 → Polynomial.aeval y p ≠ 0 := by
  set S := Algebra.adjoin ℚ (Set.range xs)
  have : Countable S := countable_adjoin_range_fin xs
  have : Countable (Polynomial S) := countable_polynomial
  let algSet : Set ℝ :=
    ⋃ (p : {p : Polynomial S // p ≠ 0}), {y : ℝ | Polynomial.aeval y p.1 = 0}
  have halg_count : algSet.Countable := by
    refine Set.countable_iUnion fun p ↦ ?_
    have hmap_ne : p.1.map (algebraMap S ℝ) ≠ 0 := by
      intro h0
      apply p.2
      exact Polynomial.map_injective (algebraMap S ℝ) Subtype.val_injective (by simpa using h0)
    have hfin : ((p.1.map (algebraMap S ℝ)).roots.toFinset : Set ℝ).Finite :=
      Finset.finite_toSet _
    refine hfin.subset ?_ |>.countable
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    have hroot : (p.1.map (algebraMap S ℝ)).IsRoot y := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact hy
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hmap_ne).mpr hroot
  have hnot_sub : ¬ Set.Ioo a b ⊆ algSet := by
    intro hsub
    have hIoo_count : (Set.Ioo a b).Countable := halg_count.mono hsub
    have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hIoo_count
    rw [Cardinal.mk_Ioo_real hab] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  obtain ⟨y, hy_mem, hy_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨y, hy_mem, fun p hp hzero ↦ hy_not ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hzero⟩

private theorem aeval_finCons_eq_eval_finSuccEquiv {n : ℕ} (xs : Fin n → ℝ) (y : ℝ)
    (f : MvPolynomial (Fin (n + 1)) ℚ) :
    let S := Algebra.adjoin ℚ (Set.range xs)
    let φ : MvPolynomial (Fin n) ℚ →+* S :=
      (MvPolynomial.aeval xs).codRestrict S fun p ↦ by
        dsimp [S]; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    MvPolynomial.aeval (Fin.cons y xs) f =
      Polynomial.aeval y ((MvPolynomial.finSuccEquiv ℚ n f).map φ) := by
  intro S φ
  induction f using MvPolynomial.induction_on with
  | C q =>
    have hC : MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.C q) =
        Polynomial.C (MvPolynomial.C q) := by
      simpa [MvPolynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℚ n).commutes q
    rw [hC, Polynomial.map_C, MvPolynomial.aeval_C, Polynomial.aeval_C]
    simp [φ]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    cases i using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j =>
      simp [φ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C]

/-- For every `n : ℕ`, there exist `n` strictly increasing algebraically independent real
numbers in `(0, 1)`. -/
theorem exists_algebraicIndependent_strictMono_Ioo (n : ℕ) :
    ∃ xs : Fin n → ℝ,
      AlgebraicIndependent ℚ xs ∧ StrictMono xs ∧ ∀ i, xs i ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, algebraicIndependent_empty_type, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨xs, hind, hmono, hioo⟩ := ih
    let hi : ℝ := if h : n = 0 then 1 else xs ⟨0, by omega⟩
    have hhi_pos : 0 < hi := by
      dsimp [hi]
      split_ifs with h0
      · norm_num
      · exact (hioo ⟨0, by omega⟩).1
    have hhi_le : hi ≤ 1 := by
      dsimp [hi]
      split_ifs with h0
      · norm_num
      · exact le_of_lt (hioo ⟨0, by omega⟩).2
    obtain ⟨y, hy_mem, hy_trans⟩ := exists_transcendental_in_Ioo xs hhi_pos
    refine ⟨Fin.cons y xs, ?_, ?_, ?_⟩
    · rw [algebraicIndependent_iff]
      intro f hf
      rw [aeval_finCons_eq_eval_finSuccEquiv] at hf
      set S := Algebra.adjoin ℚ (Set.range xs)
      set φ : MvPolynomial (Fin n) ℚ →+* S :=
        ((MvPolynomial.aeval xs).codRestrict S fun p ↦ by
          dsimp [S]; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩).toRingHom
      have hmap0 : (MvPolynomial.finSuccEquiv ℚ n f).map φ = 0 := by
        by_contra hne
        exact hy_trans _ hne hf
      have hφ_inj : Function.Injective φ := by
        intro p₁ p₂ h
        have hval : MvPolynomial.aeval xs p₁ = MvPolynomial.aeval xs p₂ :=
          congrArg Subtype.val h
        exact (algebraicIndependent_iff_injective_aeval.mp hind) hval
      have hpoly0 : MvPolynomial.finSuccEquiv ℚ n f = 0 :=
        Polynomial.map_injective φ hφ_inj (by simpa using hmap0)
      exact (MvPolynomial.finSuccEquiv ℚ n).injective (by simpa using hpoly0)
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hn0 : n ≠ 0 := by omega
          have hhi_eq : hi = xs ⟨0, by omega⟩ := by simp [hi, hn0]
          have hj_ge : xs ⟨0, by omega⟩ ≤ xs j' := hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          linarith [hy_mem.2]
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hmono (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨hy_mem.1, lt_of_lt_of_le hy_mem.2 hhi_le⟩
      | succ j =>
        simp only [Fin.cons_succ]
        exact hioo j

/-! ### Transcendence-degree pigeonhole -/

/-- Transcendence-degree pigeonhole: if `c < n` and `xs : Fin n → ℝ` is algebraically
independent over `ℚ`, then for any `z : Fin c → ℝ` there exists an index `i : Fin n` such that
`xs i` is transcendental over `Algebra.adjoin ℚ (Set.range z)` (i.e. no nonzero polynomial
over `Algebra.adjoin ℚ (Set.range z)` vanishes at `xs i`). -/
theorem exists_transcendental_over_adjoin_of_lt {c n : ℕ} (hcn : c < n)
    {xs : Fin n → ℝ} (hind : AlgebraicIndependent ℚ xs) (z : Fin c → ℝ) :
    ∃ i : Fin n,
      ∀ p : Polynomial (Algebra.adjoin ℚ (Set.range z)), p ≠ 0 → Polynomial.aeval (xs i) p ≠ 0 := by
  by_contra hall
  push Not at hall
  have halg_each : ∀ i : Fin n, IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) (xs i) := by
    intro i
    obtain ⟨p, hp, hzero⟩ := hall i
    exact ⟨p, hp, hzero⟩
  set Sz : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range z)
  set T : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range z ∪ Set.range xs)
  have hSz_le_T : Sz ≤ T := Algebra.adjoin_mono Set.subset_union_left
  let s_in_T : Set T := {u | u.1 ∈ Set.range z}
  let Sz_in_T : Subalgebra ℚ T := Algebra.adjoin ℚ s_in_T
  -- Every element of `T` is algebraic over `Sz_in_T`.
  have hT_alg : Algebra.IsAlgebraic Sz_in_T T := by
    have hT_eq : (⊤ : Subalgebra Sz_in_T T) =
        Algebra.adjoin Sz_in_T (Set.range fun i : Fin n ↦
          (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T)) := by
      symm
      refine top_unique fun u _ ↦ ?_
      have hu : u.1 ∈ Algebra.adjoin ℚ (Set.range z ∪ Set.range xs) := u.2
      let liftS : Subalgebra ℚ ℝ :=
        (Algebra.adjoin Sz_in_T (Set.range fun i : Fin n ↦
          (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T))).restrictScalars
            ℚ |>.map T.val
      have hsub : T ≤ liftS := by
        refine Algebra.adjoin_le ?_
        rintro r (⟨j, rfl⟩ | ⟨i, rfl⟩)
        · refine ⟨⟨z j, Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, rfl⟩)⟩, ?_, rfl⟩
          exact Subalgebra.algebraMap_mem _ (⟨⟨z j, _⟩, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Sz_in_T)
        · refine ⟨⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩, ?_, rfl⟩
          exact Algebra.subset_adjoin ⟨i, rfl⟩
      obtain ⟨v, hv, hvu⟩ := hsub hu
      have hveq : v = u := Subtype.ext hvu
      rwa [← hveq]
    have halg_gen : ∀ y ∈ Set.range (fun i : Fin n ↦
        (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T)),
        IsAlgebraic Sz_in_T y := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp, hzero⟩ := halg_each i
      -- Transport `p : Polynomial Sz` along the isomorphism `Sz ≃ₐ[ℚ] Sz_in_T`.
      let iso : Sz →+* Sz_in_T :=
        { toFun := fun a ↦ ⟨⟨a.1, hSz_le_T a.2⟩, by
            have ha := a.2
            have hle : Sz ≤ (Sz_in_T.map T.val) := by
              refine Algebra.adjoin_le ?_
              rintro r ⟨j, rfl⟩
              exact ⟨⟨z j, Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, rfl⟩)⟩,
                Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
            obtain ⟨v, hv, hva⟩ := hle ha
            have hv_eq : v = ⟨a.1, hSz_le_T a.2⟩ := Subtype.ext hva
            rwa [← hv_eq]⟩
          map_one' := by rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := by rfl
          map_add' := fun _ _ ↦ rfl }
      have hiso_inj : Function.Injective iso := fun a b h ↦
        Subtype.ext (congrArg (fun t : Sz_in_T ↦ t.1.1) h)
      refine ⟨p.map iso, ?_, ?_⟩
      · intro h0
        exact hp (Polynomial.map_injective iso hiso_inj (by simpa using h0))
      · apply Subtype.ext
        have hval :
            (Polynomial.aeval (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T)
              (p.map iso)).1 = Polynomial.aeval (xs i) p := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
          have h1 := Polynomial.hom_eval₂ p ((algebraMap Sz_in_T T).comp iso)
            T.val.toRingHom ⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩
          change T.val.toRingHom _ = _
          rw [h1]
          congr 1
        rw [hval, hzero]
        rfl
    have htop_alg :
        (Algebra.adjoin Sz_in_T (Set.range fun i : Fin n ↦
          (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T))).IsAlgebraic :=
      (Algebra.isAlgebraic_adjoin_iff (R := Sz_in_T)).mpr halg_gen
    rw [← hT_eq] at htop_alg
    exact ⟨fun u ↦ htop_alg u trivial⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s_in_T) T := hT_alg
  have htrdeg_le : Algebra.trdeg ℚ T ≤ Cardinal.mk s_in_T :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ s_in_T
  have hs_le : Cardinal.mk s_in_T ≤ (c : Cardinal) := by
    have hsurj : Function.Surjective
        (fun j : Fin c ↦
          (⟨⟨z j, Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, rfl⟩)⟩, ⟨j, rfl⟩⟩ : s_in_T)) := by
      rintro ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
      exact ⟨j, Subtype.ext (Subtype.ext hj)⟩
    calc
      Cardinal.mk s_in_T ≤ Cardinal.mk (Fin c) := Cardinal.mk_le_of_surjective hsurj
      _ = (c : Cardinal) := Cardinal.mk_fin c
  have hxs_T : AlgebraicIndependent ℚ
      (fun i : Fin n ↦ (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T)) := by
    have hcomp :
        (T.val ∘ fun i : Fin n ↦
          (⟨xs i, Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)⟩ : T)) = xs := by rfl
    exact (AlgHom.algebraicIndependent_iff T.val Subtype.val_injective).mp (by rwa [hcomp])
  have hn_le : (n : Cardinal) ≤ Algebra.trdeg ℚ T := by
    simpa [Cardinal.mk_fin] using hxs_T.cardinalMk_le_trdeg
  have hnc : (n : Cardinal) ≤ (c : Cardinal) := le_trans hn_le (le_trans htrdeg_le hs_le)
  have hnc_nat : n ≤ c := Nat.cast_le.mp hnc
  omega

/-! ### Local constancy of `realAlgebraicFloorModel` at a transcendental query coordinate -/

/-- A symbolic rational function `num / den` with coefficients in a subalgebra `S : Subalgebra ℚ ℝ`
and nonzero denominator `den ≠ 0`. -/
structure SymRatFunc (S : Subalgebra ℚ ℝ) where
  /-- Numerator polynomial over `S`. -/
  num : Polynomial S
  /-- Denominator polynomial over `S`. -/
  den : Polynomial S
  /-- Nonzero denominator polynomial. -/
  den_ne_zero : den ≠ 0

/-- Evaluate a `SymRatFunc S` at a real point `t : ℝ`. -/
noncomputable def SymRatFunc.eval {S : Subalgebra ℚ ℝ} (f : SymRatFunc S) (t : ℝ) : ℝ :=
  Polynomial.aeval t f.num / Polynomial.aeval t f.den

/-- A symbolic RAM value parametrized by `t : ℝ`: either a constant natural word or a rational
function in `t` over `S`. -/
inductive SymVal (S : Subalgebra ℚ ℝ) where
  /-- A constant natural word independent of `t`. -/
  | word (n : ℕ)
  /-- A rational function in `t` over `S`. -/
  | rat (f : SymRatFunc S)

/-- Evaluate a `SymVal S` at `t : ℝ`. -/
noncomputable def SymVal.eval {S : Subalgebra ℚ ℝ} : SymVal S → ℝ → ℕ ⊕ ℝ
  | .word n, _ => .inl n
  | .rat f, t => .inr (f.eval t)

/-- Symbolic state mirroring a `realAlgebraicFloorModel` state around a transcendental point `x`. -/
structure SymState (S : Subalgebra ℚ ℝ) (r : ℕ) where
  /-- Program counter (constant in a neighborhood of `x`). -/
  pc : ℕ
  /-- Symbolic register values. -/
  regs : Fin r → SymVal S
  /-- Symbolic memory values. -/
  mem : ℕ → SymVal S

/-- Evaluate a `SymState S r` at `t : ℝ`. -/
noncomputable def SymState.eval {S : Subalgebra ℚ ℝ} {r : ℕ}
    (st : SymState S r) (t : ℝ) : State realAlgebraicFloorModel r :=
  ⟨st.pc, ⟨fun i ↦ (st.regs i).eval t, fun a ↦ (st.mem a).eval t⟩⟩

@[simp]
theorem SymVal.eval_word {S : Subalgebra ℚ ℝ} (n : ℕ) (t : ℝ) :
    (SymVal.word n : SymVal S).eval t = .inl n := by rfl

@[simp]
theorem SymVal.eval_rat {S : Subalgebra ℚ ℝ} (f : SymRatFunc S) (t : ℝ) :
    (SymVal.rat f).eval t = .inr (f.eval t) := by rfl

/-- Constant symbolic rational function `c / 1` over `S`. -/
noncomputable def SymRatFunc.constMk {S : Subalgebra ℚ ℝ} (c : S) : SymRatFunc S :=
  ⟨Polynomial.C c, 1, one_ne_zero⟩

/-- Coordinate variable symbolic rational function `X / 1` over `S`. -/
noncomputable def SymRatFunc.varX (S : Subalgebra ℚ ℝ) : SymRatFunc S :=
  ⟨Polynomial.X, 1, one_ne_zero⟩

@[simp]
theorem SymRatFunc.constMk_eval {S : Subalgebra ℚ ℝ} (c : S) (t : ℝ) :
    (SymRatFunc.constMk c).eval t = c.1 := by
  simp [SymRatFunc.constMk, SymRatFunc.eval]

@[simp]
theorem SymRatFunc.varX_eval {S : Subalgebra ℚ ℝ} (t : ℝ) :
    (SymRatFunc.varX S).eval t = t := by
  simp [SymRatFunc.varX, SymRatFunc.eval]

@[simp]
theorem SymState.eval_pc {S : Subalgebra ℚ ℝ} {r : ℕ} (st : SymState S r) (t : ℝ) :
    (st.eval t).pc = st.pc := by rfl

@[simp]
theorem SymState.eval_regs {S : Subalgebra ℚ ℝ} {r : ℕ} (st : SymState S r) (t : ℝ) (i : Fin r) :
    (st.eval t).data.regs i = (st.regs i).eval t := by rfl

@[simp]
theorem SymState.eval_mem {S : Subalgebra ℚ ℝ} {r : ℕ} (st : SymState S r) (t : ℝ) (a : ℕ) :
    (st.eval t).data.mem a = (st.mem a).eval t := by rfl

private theorem continuous_aeval_subalgebra {S : Subalgebra ℚ ℝ} (p : Polynomial S) :
    Continuous (fun t : ℝ ↦ Polynomial.aeval t p) := by
  have h : (fun t : ℝ ↦ Polynomial.aeval t p) = fun t : ℝ ↦ (p.map (algebraMap S ℝ)).eval t := by
    funext t
    rw [Polynomial.eval_map]
    rfl
  rw [h]
  exact (p.map (algebraMap S ℝ)).continuous

private theorem SymRatFunc.continuousAt_of_trans {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0) (f : SymRatFunc S) :
    ContinuousAt f.eval x :=
  (continuous_aeval_subalgebra f.num).continuousAt.div
    (continuous_aeval_subalgebra f.den).continuousAt
    (htrans f.den f.den_ne_zero)

private theorem SymRatFunc.eventually_den_ne_zero {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0) (f : SymRatFunc S) :
    ∀ᶠ t in nhds x, Polynomial.aeval t f.den ≠ 0 :=
  (continuous_aeval_subalgebra f.den).continuousAt.eventually_ne (htrans f.den f.den_ne_zero)

private noncomputable abbrev SymRatFunc.const_mk {S : Subalgebra ℚ ℝ} (c : S) : SymRatFunc S :=
  SymRatFunc.constMk c

private theorem SymRatFunc.const_mk_eval {S : Subalgebra ℚ ℝ} (c : S) (t : ℝ) :
    (SymRatFunc.const_mk c).eval t = c.1 :=
  SymRatFunc.constMk_eval c t

private theorem eventually_floor_const_of_trans {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0) (f : SymRatFunc S) :
    ∀ᶠ t in nhds x, Int.floor (f.eval t) = Int.floor (f.eval x) := by
  set m : ℤ := Int.floor (f.eval x)
  set r : Polynomial S := f.num - Polynomial.C (m : S) * f.den
  by_cases hr0 : r = 0
  · have hnum : f.num = Polynomial.C (m : S) * f.den := sub_eq_zero.mp hr0
    filter_upwards [f.eventually_den_ne_zero htrans] with t ht
    have hft : f.eval t = (m : ℝ) := by
      dsimp [SymRatFunc.eval]
      rw [hnum, map_mul, Polynomial.aeval_C]
      have hcast : (algebraMap S ℝ) (m : S) = (m : ℝ) := by simp
      rw [hcast]
      field_simp [ht]
    rw [hft, Int.floor_intCast]
  · have hrx : Polynomial.aeval x r ≠ 0 := htrans r hr0
    have hne : f.eval x ≠ (m : ℝ) := by
      intro heq
      apply hrx
      dsimp [r]
      rw [map_sub, map_mul, Polynomial.aeval_C]
      have hcast : (algebraMap S ℝ) (m : S) = (m : ℝ) := by simp
      rw [hcast]
      dsimp [SymRatFunc.eval] at heq
      have hden := htrans f.den f.den_ne_zero
      field_simp [hden] at heq
      linarith
    have hgt : (m : ℝ) < f.eval x := lt_of_le_of_ne (Int.floor_le (f.eval x)) hne.symm
    have hlt : f.eval x < (m : ℝ) + 1 := Int.lt_floor_add_one (f.eval x)
    have hcont := f.continuousAt_of_trans htrans
    have h1 : ∀ᶠ t in nhds x, (m : ℝ) < f.eval t := hcont.eventually (Ioi_mem_nhds hgt)
    have h2 : ∀ᶠ t in nhds x, f.eval t < (m : ℝ) + 1 := hcont.eventually (Iio_mem_nhds hlt)
    filter_upwards [h1, h2] with t ht1 ht2
    exact Int.floor_eq_iff.mpr ⟨le_of_lt ht1, ht2⟩

private theorem eventually_natFloor_const_of_trans {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0) (f : SymRatFunc S) :
    ∀ᶠ t in nhds x, Nat.floor (f.eval t) = Nat.floor (f.eval x) := by
  by_cases hneg : f.eval x < 0
  · filter_upwards [(f.continuousAt_of_trans htrans).eventually (Iio_mem_nhds hneg)] with t ht
    rw [Nat.floor_of_nonpos (le_of_lt ht), Nat.floor_of_nonpos (le_of_lt hneg)]
  · push Not at hneg
    filter_upwards [eventually_floor_const_of_trans htrans f] with t ht
    have hfx : 0 ≤ Int.floor (f.eval x) := Int.floor_nonneg.mpr hneg
    have hft : 0 ≤ Int.floor (f.eval t) := by rw [ht]; exact hfx
    have h1 : (Nat.floor (f.eval t) : ℤ) = Int.floor (f.eval t) := by
      have : 0 ≤ f.eval t := Int.floor_nonneg.mp hft
      exact Int.natCast_floor_eq_floor this
    have h2 : (Nat.floor (f.eval x) : ℤ) = Int.floor (f.eval x) :=
      Int.natCast_floor_eq_floor hneg
    omega

private theorem eventually_evalAlgFloorOp_step {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0)
    (op : AlgFloorOp) (args : Fin op.arity → SymVal S) (v : ℕ ⊕ ℝ)
    (h : evalAlgFloorOp op (fun i ↦ (args i).eval x) = some v) :
    ∃ sv : SymVal S, ∀ᶠ t in nhds x,
      evalAlgFloorOp op (fun i ↦ (args i).eval t) = some (sv.eval t) := by
  cases op with
  | wordAdd =>
    rw [evalAlgFloorOp_wordAdd] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a + b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordAdd, SymVal.eval, h0, h1]
  | wordSub =>
    rw [evalAlgFloorOp_wordSub] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        simp only [SymVal.eval, h0, h1] at h
        split_ifs at h with hle
        refine ⟨.word (a - b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordSub, SymVal.eval, h0, h1, hle, ↓reduceIte]
  | wordMul =>
    rw [evalAlgFloorOp_wordMul] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a * b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordMul, SymVal.eval, h0, h1]
  | wordDiv =>
    rw [evalAlgFloorOp_wordDiv] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        simp only [SymVal.eval, h0, h1] at h
        split_ifs at h with hb0
        refine ⟨.word (a / b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordDiv, SymVal.eval, h0, h1, hb0, ↓reduceIte]
  | wordMod =>
    rw [evalAlgFloorOp_wordMod] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        simp only [SymVal.eval, h0, h1] at h
        split_ifs at h with hb0
        refine ⟨.word (a % b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordMod, SymVal.eval, h0, h1, hb0, ↓reduceIte]
  | wordAnd =>
    rw [evalAlgFloorOp_wordAnd] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a &&& b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordAnd, SymVal.eval, h0, h1]
  | wordOr =>
    rw [evalAlgFloorOp_wordOr] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a ||| b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordOr, SymVal.eval, h0, h1]
  | wordXor =>
    rw [evalAlgFloorOp_wordXor] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a ^^^ b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordXor, SymVal.eval, h0, h1]
  | wordShl =>
    rw [evalAlgFloorOp_wordShl] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a <<< b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordShl, SymVal.eval, h0, h1]
  | wordShr =>
    rw [evalAlgFloorOp_wordShr] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word b =>
        refine ⟨.word (a >>> b), Filter.Eventually.of_forall fun t ↦ ?_⟩
        simp only [evalAlgFloorOp_wordShr, SymVal.eval, h0, h1]
  | add =>
    rw [evalAlgFloorOp_add] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        refine ⟨.rat ⟨f₁.num * f₂.den + f₂.num * f₁.den, f₁.den * f₂.den,
          mul_ne_zero f₁.den_ne_zero f₂.den_ne_zero⟩, ?_⟩
        filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans]
          with t ht₁ ht₂
        simp only [evalAlgFloorOp_add, SymVal.eval, h0, h1,
                    SymRatFunc.eval, map_add, map_mul]
        congr 2
        field_simp [ht₁, ht₂]
  | sub =>
    rw [evalAlgFloorOp_sub] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        refine ⟨.rat ⟨f₁.num * f₂.den - f₂.num * f₁.den, f₁.den * f₂.den,
          mul_ne_zero f₁.den_ne_zero f₂.den_ne_zero⟩, ?_⟩
        filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans]
          with t ht₁ ht₂
        simp only [evalAlgFloorOp_sub, SymVal.eval, h0, h1,
                    SymRatFunc.eval, map_sub, map_mul]
        congr 2
        field_simp [ht₁, ht₂]
  | mul =>
    rw [evalAlgFloorOp_mul] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        refine ⟨.rat ⟨f₁.num * f₂.num, f₁.den * f₂.den,
          mul_ne_zero f₁.den_ne_zero f₂.den_ne_zero⟩, ?_⟩
        filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans]
          with t ht₁ ht₂
        simp only [evalAlgFloorOp_mul, SymVal.eval, h0, h1,
                    SymRatFunc.eval, map_mul]
        congr 2
        field_simp [ht₁, ht₂]
  | div =>
    rw [evalAlgFloorOp_div] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        simp only [SymVal.eval, h0, h1] at h
        split_ifs at h with hf20
        have hnum2_ne : f₂.num ≠ 0 := by
          intro hzero
          apply hf20
          simp [SymRatFunc.eval, hzero]
        have hev_num2 : ∀ᶠ t in nhds x, Polynomial.aeval t f₂.num ≠ 0 :=
          (continuous_aeval_subalgebra f₂.num).continuousAt.eventually_ne (htrans f₂.num hnum2_ne)
        refine ⟨.rat ⟨f₁.num * f₂.den, f₁.den * f₂.num,
          mul_ne_zero f₁.den_ne_zero hnum2_ne⟩, ?_⟩
        filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans,
          hev_num2] with t ht₁ ht₂ htn₂
        have hf2t : f₂.eval t ≠ 0 := div_ne_zero htn₂ ht₂
        simp only [evalAlgFloorOp_div, SymVal.eval, h0, h1, hf2t, ↓reduceIte]
        simp only [SymRatFunc.eval, map_mul]
        congr 2
        field_simp [ht₁, ht₂, htn₂]
  | neg =>
    rw [evalAlgFloorOp_neg] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      refine ⟨.rat ⟨-f₁.num, f₁.den, f₁.den_ne_zero⟩, Filter.Eventually.of_forall fun t ↦ ?_⟩
      simp only [evalAlgFloorOp_neg, SymVal.eval, h0, SymRatFunc.eval, map_neg, neg_div]
  | toReal =>
    rw [evalAlgFloorOp_toReal] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      refine ⟨.rat (SymRatFunc.const_mk (a : S)), Filter.Eventually.of_forall fun t ↦ ?_⟩
      simp only [evalAlgFloorOp_toReal, SymVal.eval, h0, SymRatFunc.const_mk_eval]
      rfl
  | floorReal =>
    rw [evalAlgFloorOp_floorReal] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      refine ⟨.rat (SymRatFunc.const_mk ((Int.floor (f₁.eval x) : ℤ) : S)), ?_⟩
      filter_upwards [eventually_floor_const_of_trans htrans f₁] with t ht
      simp only [evalAlgFloorOp_floorReal, SymVal.eval, h0, SymRatFunc.const_mk_eval, ht]
      rfl
  | natFloor =>
    rw [evalAlgFloorOp_natFloor] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      refine ⟨.word (Nat.floor (f₁.eval x)), ?_⟩
      filter_upwards [eventually_natFloor_const_of_trans htrans f₁] with t ht
      simp only [evalAlgFloorOp_natFloor, SymVal.eval, h0, ht]

private theorem eventually_evalTest_const {S : Subalgebra ℚ ℝ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0)
    (test : Cslib.GenericRAM.Algebraic.Test) (args : Fin 2 → SymVal S) (b : Bool)
    (h : Cslib.GenericRAM.Algebraic.evalTest (fun u v : ℝ ↦ some (decide (u < v))) test
      (fun i ↦ (args i).eval x) = some b) :
    ∀ᶠ t in nhds x,
      Cslib.GenericRAM.Algebraic.evalTest (fun u v : ℝ ↦ some (decide (u < v))) test
        (fun i ↦ (args i).eval t) = some b := by
  cases test with
  | wordEq =>
    dsimp [Cslib.GenericRAM.Algebraic.evalTest] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word c =>
        simp only [SymVal.eval, h0, h1, Option.some.injEq] at h
        refine Filter.Eventually.of_forall fun t ↦ ?_
        simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, h]
  | wordLt =>
    dsimp [Cslib.GenericRAM.Algebraic.evalTest] at h
    cases h0 : args 0 with
    | rat _ => simp [SymVal.eval, h0] at h
    | word a =>
      cases h1 : args 1 with
      | rat _ => simp [SymVal.eval, h0, h1] at h
      | word c =>
        simp only [SymVal.eval, h0, h1, Option.some.injEq] at h
        refine Filter.Eventually.of_forall fun t ↦ ?_
        simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, h]
  | eq =>
    dsimp [Cslib.GenericRAM.Algebraic.evalTest] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        simp only [SymVal.eval, h0, h1, Option.some.injEq] at h
        set d : Polynomial S := f₁.num * f₂.den - f₂.num * f₁.den
        by_cases hd0 : d = 0
        · have heq_poly : f₁.num * f₂.den = f₂.num * f₁.den := sub_eq_zero.mp hd0
          have hfx : f₁.eval x = f₂.eval x := by
            dsimp [SymRatFunc.eval]
            have h1x := htrans f₁.den f₁.den_ne_zero
            have h2x := htrans f₂.den f₂.den_ne_zero
            have hpoly := congrArg (Polynomial.aeval x) heq_poly
            simp only [map_mul] at hpoly
            field_simp [h1x, h2x]
            linarith
          have hb : b = true := by rw [← h]; simp [hfx]
          filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans]
            with t ht₁ ht₂
          have hft : f₁.eval t = f₂.eval t := by
            dsimp [SymRatFunc.eval]
            have hpoly := congrArg (Polynomial.aeval t) heq_poly
            simp only [map_mul] at hpoly
            field_simp [ht₁, ht₂]
            linarith
          simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, hft, hb]
        · have hdx : Polynomial.aeval x d ≠ 0 := htrans d hd0
          have hne_x : f₁.eval x ≠ f₂.eval x := by
            intro heq
            apply hdx
            dsimp [d, SymRatFunc.eval] at heq ⊢
            have h1x := htrans f₁.den f₁.den_ne_zero
            have h2x := htrans f₂.den f₂.den_ne_zero
            rw [map_sub, map_mul, map_mul]
            field_simp [h1x, h2x] at heq
            linarith
          have hb : b = false := by rw [← h]; simp [hne_x]
          have hcont : ContinuousAt (fun t ↦ f₁.eval t - f₂.eval t) x :=
            (f₁.continuousAt_of_trans htrans).sub (f₂.continuousAt_of_trans htrans)
          filter_upwards [hcont.eventually_ne (sub_ne_zero.mpr hne_x)] with t ht
          have hne_t : f₁.eval t ≠ f₂.eval t := sub_ne_zero.mp ht
          simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, hne_t, hb]
  | lt =>
    dsimp [Cslib.GenericRAM.Algebraic.evalTest] at h
    cases h0 : args 0 with
    | word _ => simp [SymVal.eval, h0] at h
    | rat f₁ =>
      cases h1 : args 1 with
      | word _ => simp [SymVal.eval, h0, h1] at h
      | rat f₂ =>
        simp only [SymVal.eval, h0, h1, Option.some.injEq] at h
        rcases lt_trichotomy (f₁.eval x) (f₂.eval x) with hlt | heq | hgt
        · have hb : b = true := by rw [← h]; simp [hlt]
          have hcont : ContinuousAt (fun t ↦ f₂.eval t - f₁.eval t) x :=
            (f₂.continuousAt_of_trans htrans).sub (f₁.continuousAt_of_trans htrans)
          filter_upwards [hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))] with t ht
          have htlt : f₁.eval t < f₂.eval t := sub_pos.mp ht
          simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, htlt, hb]
        · have hb : b = false := by rw [← h]; simp [heq]
          set d : Polynomial S := f₁.num * f₂.den - f₂.num * f₁.den
          have hd0 : d = 0 := by
            by_contra hne
            apply htrans d hne
            dsimp [d, SymRatFunc.eval] at heq ⊢
            have h1x := htrans f₁.den f₁.den_ne_zero
            have h2x := htrans f₂.den f₂.den_ne_zero
            rw [map_sub, map_mul, map_mul]
            field_simp [h1x, h2x] at heq
            linarith
          have heq_poly : f₁.num * f₂.den = f₂.num * f₁.den := sub_eq_zero.mp hd0
          filter_upwards [f₁.eventually_den_ne_zero htrans, f₂.eventually_den_ne_zero htrans]
            with t ht₁ ht₂
          have hft : f₁.eval t = f₂.eval t := by
            dsimp [SymRatFunc.eval]
            have hpoly := congrArg (Polynomial.aeval t) heq_poly
            simp only [map_mul] at hpoly
            field_simp [ht₁, ht₂]
            linarith
          simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, hft, hb]
        · have hb : b = false := by rw [← h]; simp [not_lt_of_gt hgt]
          have hcont : ContinuousAt (fun t ↦ f₁.eval t - f₂.eval t) x :=
            (f₁.continuousAt_of_trans htrans).sub (f₂.continuousAt_of_trans htrans)
          filter_upwards [hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))] with t ht
          have htgt : f₂.eval t < f₁.eval t := sub_pos.mp ht
          simp [Cslib.GenericRAM.Algebraic.evalTest, SymVal.eval, h0, h1, not_lt_of_gt htgt, hb]

private theorem eventually_step_realAlgebraicFloor {S : Subalgebra ℚ ℝ} {r : ℕ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0)
    (p : Program realAlgebraicFloorModel r) (st : SymState S r) :
    (∀ t', Next () p (st.eval x) t' →
      ∃ st' : SymState S r, st'.eval x = t' ∧
        ∀ᶠ t in nhds x, Next () p (st.eval t) (st'.eval t)) ∧
    (∀ w : ℕ, step () p (st.eval x) = .halt (.inl w) →
      ∀ᶠ t in nhds x, step () p (st.eval t) = .halt (.inl w)) := by
  constructor
  · intro t' hnext
    dsimp [Next, step] at hnext
    cases hpc : p[st.pc]? with
    | none =>
      rw [show p[(st.eval x).pc]? = none from hpc] at hnext
      cases hnext
    | some instr =>
      rw [show p[(st.eval x).pc]? = some instr from hpc] at hnext
      cases instr with
      | op o =>
        cases hopt : o.eval () (st.eval x).data with
        | none => simp [hopt] at hnext
        | some d' =>
          simp only [hopt, Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hnext
          cases o with
          | const dst k =>
            simp only [Op.eval, SymState.eval, Option.bind_eq_some_iff] at hopt
            obtain ⟨v, hv, hput⟩ := hopt
            simp only [Data.put, ↓reduceIte, Option.some.injEq] at hput
            cases k with
            | word wn =>
              simp only [Cslib.GenericRAM.Algebraic.constant, Option.some.injEq] at hv
              subst hv
              refine ⟨⟨st.pc + 1, Function.update st.regs dst (.word wn), st.mem⟩, ?_,
                Filter.Eventually.of_forall fun t ↦ ?_⟩
              · rw [← hnext, ← hput]
                ext i
                · rfl
                · dsimp [SymState.eval, Data.set]
                  by_cases hi : i = dst <;> simp [hi, SymVal.eval]
                · rfl
              · dsimp [Next, step, SymState.eval]
                simp only [↓reduceIte, hpc, Op.eval, Cslib.GenericRAM.Algebraic.constant,
                  Option.bind_some, Data.put, Outcome.continue, Outcome.next.injEq]
                ext i
                · rfl
                · dsimp [Data.set]
                  by_cases hi : i = dst <;> simp [hi, SymVal.eval]
                · rfl
            | rational q =>
              simp only [Cslib.GenericRAM.Algebraic.constant] at hv
              split_ifs at hv with hden
              simp only [Option.some.injEq] at hv
              subst hv
              let sv : SymVal S := .rat (SymRatFunc.const_mk (algebraMap ℚ S q))
              refine ⟨⟨st.pc + 1, Function.update st.regs dst sv, st.mem⟩, ?_,
                Filter.Eventually.of_forall fun t ↦ ?_⟩
              · rw [← hnext, ← hput]
                ext i
                · rfl
                · dsimp [SymState.eval, Data.set, sv]
                  by_cases hi : i = dst
                  · subst hi
                    simp [SymVal.eval, Rat.cast_def]
                  · simp [hi]
                · rfl
              · dsimp [Next, step, SymState.eval]
                simp only [↓reduceIte, hpc, Op.eval, Cslib.GenericRAM.Algebraic.constant, hden,
                  Option.bind_some, Data.put, Outcome.continue, Outcome.next.injEq]
                ext i
                · rfl
                · dsimp [Data.set, sv]
                  by_cases hi : i = dst
                  · subst hi
                    simp [SymVal.eval, Rat.cast_def]
                  · simp [hi]
                · rfl
          | copy dst src =>
            simp only [Op.eval, SymState.eval, Data.move, ↓reduceIte, Option.some.injEq] at hopt
            refine ⟨⟨st.pc + 1, Function.update st.regs dst (st.regs src), st.mem⟩, ?_,
              Filter.Eventually.of_forall fun t ↦ ?_⟩
            · rw [← hnext, ← hopt]
              ext i
              · rfl
              · dsimp [SymState.eval, Data.set]
                by_cases hi : i = dst <;> simp [hi]
              · rfl
            · dsimp [Next, step, SymState.eval]
              simp only [↓reduceIte, hpc, Op.eval, Data.move, Outcome.continue, Outcome.next.injEq]
              ext i
              · rfl
              · dsimp [Data.set]
                by_cases hi : i = dst <;> simp [hi]
              · rfl
          | alu f dst args =>
            simp only [Op.eval, SymState.eval, Option.bind_eq_some_iff] at hopt
            obtain ⟨v, hv, hput⟩ := hopt
            simp only [Data.put, ↓reduceIte, Option.some.injEq] at hput
            obtain ⟨sv, hev⟩ :=
              eventually_evalAlgFloorOp_step htrans f (fun i ↦ st.regs (args i)) v hv
            refine ⟨⟨st.pc + 1, Function.update st.regs dst sv, st.mem⟩, ?_, ?_⟩
            · have hx := hev.self_of_nhds
              change evalAlgFloorOp f (fun i ↦ (st.regs (args i)).eval x) = some v at hv
              rw [hv, Option.some.injEq] at hx
              rw [← hnext, ← hput]
              ext i
              · rfl
              · dsimp [SymState.eval, Data.set]
                by_cases hi : i = dst
                · subst hi; simp [hx]
                · simp [hi]
              · rfl
            · filter_upwards [hev] with t ht
              dsimp [Next, step, SymState.eval]
              simp only [hpc, Op.eval]
              have ht' :
                  evalAlgFloorOp f ((fun i ↦ (st.regs i).eval t) ∘ args) = some (sv.eval t) := ht
              rw [ht']
              simp only [Option.bind_some, Data.put, Outcome.continue, ↓reduceIte,
                Outcome.next.injEq]
              ext i
              · rfl
              · dsimp [Data.set]
                by_cases hi : i = dst <;> simp [hi]
              · rfl
          | load dst addr =>
            simp only [Op.eval, SymState.eval, Option.bind_eq_some_iff] at hopt
            obtain ⟨addrN, haddr, hmove⟩ := hopt
            simp only [Data.move, ↓reduceIte, Option.some.injEq] at hmove
            cases ha : st.regs addr with
            | rat _ => simp [SymVal.eval, ha] at haddr
            | word addrVal =>
              simp only [SymVal.eval, ha, Option.some.injEq] at haddr
              subst haddr
              refine ⟨⟨st.pc + 1, Function.update st.regs dst (st.mem addrVal), st.mem⟩, ?_,
                Filter.Eventually.of_forall fun t ↦ ?_⟩
              · rw [← hnext, ← hmove]
                ext i
                · rfl
                · dsimp [SymState.eval, Data.set]
                  by_cases hi : i = dst <;> simp [hi]
                · rfl
              · dsimp [Next, step, SymState.eval]
                simp only [↓reduceIte, hpc, Op.eval, SymVal.eval, ha, Option.bind_some, Data.move,
                  Outcome.continue, Outcome.next.injEq]
                ext i
                · rfl
                · dsimp [Data.set]
                  by_cases hi : i = dst <;> simp [hi]
                · rfl
          | store addr src =>
            simp only [Op.eval, SymState.eval, Option.bind_eq_some_iff] at hopt
            obtain ⟨addrN, haddr, hwr⟩ := hopt
            simp only [↓reduceIte, Option.some.injEq] at hwr
            cases ha : st.regs addr with
            | rat _ => simp [SymVal.eval, ha] at haddr
            | word addrVal =>
              simp only [SymVal.eval, ha, Option.some.injEq] at haddr
              subst haddr
              refine ⟨⟨st.pc + 1, st.regs, Function.update st.mem addrVal (st.regs src)⟩, ?_,
                Filter.Eventually.of_forall fun t ↦ ?_⟩
              · rw [← hnext, ← hwr]
                ext a
                · rfl
                · rfl
                · dsimp [SymState.eval, Data.write]
                  by_cases hq : a = addrVal <;> simp [hq]
              · dsimp [Next, step, SymState.eval]
                simp only [↓reduceIte, hpc, Op.eval, SymVal.eval, ha, Option.bind_some,
                  Outcome.continue, Outcome.next.injEq]
                ext a
                · rfl
                · rfl
                · dsimp [Data.write]
                  by_cases hq : a = addrVal <;> simp [hq]
      | jump target =>
        simp only [Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hnext
        refine ⟨⟨target, st.regs, st.mem⟩, ?_, Filter.Eventually.of_forall fun t ↦ ?_⟩
        · exact hnext
        · dsimp [Next, step, SymState.eval]
          simp [hpc, Outcome.continue]
      | branch cond target =>
        cases cond with
        | test tf args =>
          cases hopt : Cond.eval () (.test tf args) (st.eval x).data with
          | none => simp [hopt] at hnext
          | some b =>
            simp only [hopt, Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hnext
            have hev := eventually_evalTest_const htrans tf (fun i ↦ st.regs (args i)) b hopt
            refine ⟨⟨if b then target else st.pc + 1, st.regs, st.mem⟩, ?_, ?_⟩
            · exact hnext
            · filter_upwards [hev] with t ht
              dsimp [Next, step, SymState.eval]
              simp only [hpc, Cond.eval]
              change (match Cslib.GenericRAM.Algebraic.evalTest
                  (fun u v : ℝ ↦ some (decide (u < v))) tf (fun i ↦ (st.regs (args i)).eval t) with
                | some b' => Outcome.next ⟨if b' then target else st.pc + 1, _⟩
                | none => Outcome.fault) = _
              rw [ht]
      | halt _ =>
        simp at hnext
  · intro w hhalt
    dsimp [step] at hhalt
    cases hpc : p[st.pc]? with
    | none =>
      rw [show p[(st.eval x).pc]? = none from hpc] at hhalt
      cases hhalt
    | some instr =>
      rw [show p[(st.eval x).pc]? = some instr from hpc] at hhalt
      cases instr with
      | op o =>
        cases hopt : o.eval () (st.eval x).data <;>
          simp [hopt, Outcome.continue] at hhalt
      | jump _ => simp [Outcome.continue] at hhalt
      | branch c _ =>
        cases hopt : c.eval () (st.eval x).data <;>
          simp [hopt, Outcome.continue] at hhalt
      | halt i =>
        simp only [Outcome.halt.injEq, SymState.eval] at hhalt
        cases hi : st.regs i with
        | rat _ => simp [SymVal.eval, hi] at hhalt
        | word wn =>
          simp only [SymVal.eval, hi, Sum.inl.injEq] at hhalt
          subst hhalt
          refine Filter.Eventually.of_forall fun t ↦ ?_
          dsimp [step, SymState.eval]
          simp [hpc, hi, SymVal.eval]

/-- Local constancy at a transcendental query coordinate in `realAlgebraicFloorModel`:
if `st.eval x` halts with word output `.inl w` and `x` is transcendental over `S`, then
`st.eval t` halts with the exact same word output `.inl w` for all `t` in a neighborhood of `x`. -/
theorem executes_realAlgebraicFloor_locally_constant {S : Subalgebra ℚ ℝ} {r : ℕ} {x : ℝ}
    (htrans : ∀ p : Polynomial S, p ≠ 0 → Polynomial.aeval x p ≠ 0)
    (p : Program realAlgebraicFloorModel r) (st : SymState S r) (w steps : ℕ)
    (hexec : Executes () p (st.eval x) (.inl w) steps) :
    ∀ᶠ t in nhds x, Executes () p (st.eval t) (.inl w) steps := by
  obtain ⟨u, m, hruns, hhalt, rfl⟩ := hexec
  have hruns_ev : ∀ m' (st₀ : SymState S r) (u' : State realAlgebraicFloorModel r),
      Runs () p (st₀.eval x) u' m' →
      ∃ st₁ : SymState S r, st₁.eval x = u' ∧
        ∀ᶠ t in nhds x, Runs () p (st₀.eval t) (st₁.eval t) m' := by
    intro m'
    induction m' with
    | zero =>
      intro st₀ u' hr
      cases hr
      exact ⟨st₀, rfl, Filter.Eventually.of_forall fun _ ↦ .refl _⟩
    | succ m' ih =>
      intro st₀ u' hr
      obtain ⟨mid, hstep, hrest⟩ := hr.succ'
      obtain ⟨st_mid, hmid_eq, hstep_ev⟩ :=
        (eventually_step_realAlgebraicFloor htrans p st₀).1 mid hstep
      rw [← hmid_eq] at hrest
      obtain ⟨st₁, hu'_eq, hrest_ev⟩ := ih st_mid u' hrest
      refine ⟨st₁, hu'_eq, ?_⟩
      filter_upwards [hstep_ev, hrest_ev] with t ht1 ht2
      exact ht2.head _ _ _ _ ht1
  obtain ⟨st₁, hu_eq, hruns_f⟩ := hruns_ev m st u hruns
  rw [← hu_eq] at hhalt
  have hhalt_f := (eventually_step_realAlgebraicFloor htrans p st₁).2 w hhalt
  filter_upwards [hruns_f, hhalt_f] with t ht1 ht2
  exact ⟨st₁.eval t, m, ht1, ht2, rfl⟩

end Papers.arxiv_2302_11821
