module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DoubleSchubert.SingleSchubert
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity, Structure Constants, and Finite Dual Support for Schubert Polynomials

Building on the canonical single Schubert polynomials `Combinatorics.DoubleSchubert.schubertPoly`
and basis `Combinatorics.DoubleSchubert.schubertPolyBasis` from
`PaperLib.Combinatorics.DoubleSchubert.SingleSchubert`, this module establishes the properties
needed for `arXiv:2311.18099` (*Dual Schubert polynomials via a Cauchy identity*):

1. **Constant-term and uniqueness bridges**: `constantCoeff_schubertPoly`,
   `constantCoeff_divDiff_schubertPoly`, and the divided-difference uniqueness criterion
   `eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero`.
2. **Homogeneity**: `schubertPoly_isHomogeneous` ($\deg \mathfrak{S}_w = \ell(w)$) and
   `schubertPoly_vars_lt_of_mem_symmSubgroup`.
3. **Littlewood–Richardson structure constants**: `lrCoeff`, `lrCoeff_eq_constantCoeff_divDiff`,
   `lrCoeff_eq_algebraMap_int`, `coxeterLength_eq_add_of_lrCoeff_ne_zero`,
   `finite_support_lrCoeff`, `finite_support_lrCoeff_middle`, `schubertPoly_mul_eq_sum`, and
   `lrCoeff_comm`.
4. **Dual Schubert coordinate finiteness**: `finite_support_schubertPolyBasis_repr_monomial`.

## Main declarations

* `constantCoeff_schubertPoly`, `constantCoeff_divDiff_schubertPoly`,
  `eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero`.
* `schubertPoly_isHomogeneous`, `schubertPoly_vars_lt_of_mem_symmSubgroup`.
* `lrCoeff`, `lrCoeff_eq_constantCoeff_divDiff`, `lrCoeff_eq_algebraMap_int`,
  `coxeterLength_eq_add_of_lrCoeff_ne_zero`, `finite_support_lrCoeff`,
  `finite_support_lrCoeff_middle`, `schubertPoly_mul_eq_sum`, `lrCoeff_comm`.
* `finite_support_schubertPolyBasis_repr_monomial`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 1 (Schubert basis and Littlewood–Richardson expansion)
  * Section 2.2 (ordinary Schubert polynomials)
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section SchubertPolynomials

variable {R : Type*} [CommRing R]

private lemma evalZero_eq_constantCoeff (p : MvPolynomial ℕ R) :
    MvPolynomial.eval (fun _ ↦ (0 : R)) p = MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i _ => simp

/-- Constant term of $\mathfrak{S}_w$ is $\delta_{1, w}$. -/
theorem constantCoeff_schubertPoly (w : SymmInf) [Decidable (w = 1)] :
    MvPolynomial.constantCoeff (schubertPoly R w) = if w = 1 then 1 else 0 := by
  rw [← evalZero_eq_constantCoeff, evalZero_schubertPoly]

/-- Constant term of $\partial^v \mathfrak{S}_u$ is $\delta_{u, v}$. -/
theorem constantCoeff_divDiff_schubertPoly (u v : SymmInf) [Decidable (u = v)] :
    MvPolynomial.constantCoeff (divDiff R v (schubertPoly R u)) = if u = v then 1 else 0 := by
  rw [← evalZero_eq_constantCoeff, evalZero_divDiff_schubertPoly]

/-- Uniqueness criterion for ordinary polynomials: vanishing constant term and vanishing of all
adjacent divided differences implies zero. -/
theorem eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero
    {P : MvPolynomial ℕ R} (hc : MvPolynomial.constantCoeff P = 0)
    (hdiff : ∀ i : ℕ, adjNatDivDiff R i P = 0) : P = 0 := by
  have hvars : P.vars = ∅ := by
    by_contra hne
    have hnonempty : P.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    set k := P.vars.max' hnonempty
    have hswap : MvPolynomial.rename (Equiv.swap k (k + 1)) P = P :=
      (adjNatDivDiff_eq_zero_iff k).mp (hdiff k)
    obtain ⟨m, hm_supp, hmk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp
      (Finset.max'_mem P.vars hnonempty)
    have hm'_supp : m.mapDomain (Equiv.swap k (k + 1)) ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hswap,
        MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap k (k + 1)).injective]
      exact MvPolynomial.mem_support_iff.mp hm_supp
    have hm'k1 : k + 1 ∈ (m.mapDomain (Equiv.swap k (k + 1))).support := by
      have h := Finsupp.mapDomain_apply_of_injective (Equiv.swap k (k + 1)).injective m k
      rw [Equiv.swap_apply_left] at h
      rw [Finsupp.mem_support_iff, h]
      exact Finsupp.mem_support_iff.mp hmk
    have := Finset.le_max' P.vars (k + 1)
      ((MvPolynomial.mem_vars_iff_mem_support (k + 1)).mpr ⟨_, hm'_supp, hm'k1⟩)
    omega
  have hcP := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
  rw [hcP, MvPolynomial.constantCoeff_C] at hc
  rw [hcP, hc, map_zero]

private lemma adjNatDivDiff_isHomogeneous {i d : ℕ} {f : MvPolynomial ℕ R}
    (hf : f.IsHomogeneous (d + 1)) : (adjNatDivDiff R i f).IsHomogeneous d := by
  classical
  set g := adjNatDivDiff R i f
  have hmul : ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * g).IsHomogeneous (d + 1) := by
    rw [mul_adjNatDivDiff]
    exact hf.sub (MvPolynomial.IsHomogeneous.rename_isHomogeneous hf)
  have hlin : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ R).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X R i).sub (MvPolynomial.isHomogeneous_X R (i + 1))
  have hcomp : ∀ k : ℕ, k ≠ d → g.homogeneousComponent k = 0 := fun k hkd ↦ by
    apply (PaperLib.MvPolynomial.isLeftRegular_X_sub_X (R := R)
      (Nat.ne_of_lt (Nat.lt_succ_self i)))
    dsimp only
    rw [mul_zero]
    have heq : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g.homogeneousComponent k =
        ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * g).homogeneousComponent (k + 1) := by
      have hdecomp := MvPolynomial.sum_homogeneousComponent g
      conv_rhs => rw [← hdecomp, Finset.mul_sum, map_sum]
      by_cases hk : k < g.totalDegree + 1
      · symm
        rw [Finset.sum_eq_single k]
        · have hk1 : ((MvPolynomial.X i - MvPolynomial.X (i + 1)) *
              g.homogeneousComponent k).IsHomogeneous (k + 1) :=
            add_comm 1 k ▸ hlin.mul (MvPolynomial.homogeneousComponent_isHomogeneous k g)
          ext α
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with hα
          · rfl
          · exact (hk1.coeff_eq_zero hα).symm
        · intro m _ hm
          have hm1 : ((MvPolynomial.X i - MvPolynomial.X (i + 1)) *
              g.homogeneousComponent m).IsHomogeneous (m + 1) :=
            add_comm 1 m ▸ hlin.mul (MvPolynomial.homogeneousComponent_isHomogeneous m g)
          ext α
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
          split_ifs with hα
          · exact hm1.coeff_eq_zero (by omega)
          · rfl
        · intro hnot
          exact absurd (Finset.mem_range.mpr hk) hnot
      · have hg0 : g.homogeneousComponent k = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)
        rw [hg0, mul_zero]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm1 : ((MvPolynomial.X i - MvPolynomial.X (i + 1)) *
            g.homogeneousComponent m).IsHomogeneous (m + 1) :=
          add_comm 1 m ▸ hlin.mul (MvPolynomial.homogeneousComponent_isHomogeneous m g)
        ext α
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split_ifs with hα
        · have hm' := Finset.mem_range.mp hm
          exact hm1.coeff_eq_zero (by omega)
        · rfl
    rw [heq]
    ext α
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hα
    · exact hmul.coeff_eq_zero (by omega)
    · rfl
  rw [← MvPolynomial.sum_homogeneousComponent g]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  by_cases hkd : k = d
  · subst hkd
    exact MvPolynomial.homogeneousComponent_isHomogeneous k g
  · rw [hcomp k hkd]
    exact MvPolynomial.isHomogeneous_zero ℕ R d

private lemma prod_adjNatDivDiff_isHomogeneous :
    ∀ (M : List ℕ) (f : MvPolynomial ℕ R) (d : ℕ),
      M.length ≤ d → f.IsHomogeneous d →
      (((M.map (adjNatDivDiff R)).prod) f).IsHomogeneous (d - M.length)
  | [], f, d, _, hf => by simpa using hf
  | i :: M, f, d, hle, hf => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons] at hle ⊢
    have hih := prod_adjNatDivDiff_isHomogeneous M f d (by omega) hf
    obtain ⟨k, hk⟩ : ∃ k, d - M.length = k + 1 := ⟨d - M.length - 1, by omega⟩
    rw [hk] at hih
    rw [show d - (M.length + 1) = k by omega]
    exact adjNatDivDiff_isHomogeneous hih

/-- Every Schubert polynomial $\mathfrak{S}_w$ is homogeneous of degree $\ell(w)$. -/
theorem schubertPoly_isHomogeneous (w : SymmInf) :
    (schubertPoly R w).IsHomogeneous (coxeterLength w) := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  have hw' : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (Nat.le_succ n) hw
  have htop : (schubertPoly R (longestPerm n)).IsHomogeneous ((n + 1).choose 2) := by
    rw [schubertPoly_longestPerm]
    refine MvPolynomial.isHomogeneous_monomial (1 : R) ?_
    rw [Finsupp.degree_apply, ← coxeterLength_longestPerm n, ← sum_lehmerCode_eq_coxeterLength]
    rfl
  set u := w⁻¹ * longestPerm n
  have hlen : coxeterLength u + coxeterLength w = (n + 1).choose 2 :=
    coxeterLength_inv_mul_longestPerm_add hw'
  obtain ⟨L, hprod, hLlen⟩ := exists_reduced_word u
  rw [schubertPoly_eq_divDiff_longestPerm hw', divDiff_eq_prod_of_reduced hprod hLlen]
  have hdeg : L.length ≤ (n + 1).choose 2 := by rw [hLlen]; omega
  simpa [show (n + 1).choose 2 - L.length = coxeterLength w by rw [hLlen]; omega] using
    prod_adjNatDivDiff_isHomogeneous L _ _ hdeg htop

/-- Every variable occurring in $\mathfrak{S}_w$ for $w \in S_n$ has index $< n$ (in fact,
$i + 1 < n$ when $n \ge 1$). -/
theorem vars_schubertPoly_lt_of_mem_symmSubgroup {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) {i : ℕ} (hi : i ∈ (schubertPoly R w).vars) : i < n := by
  obtain ⟨m, hm, hmi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  have hle := (mem_staircaseSubmodule_iff.mp (schubertPoly_mem_staircaseSubmodule hw)) m hm i
  have hpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
  omega

variable (R) in
/-- The generalized Littlewood–Richardson coefficient $c_{uv}^w$ in
$\mathfrak{S}_u \cdot \mathfrak{S}_v = \sum_w c_{uv}^w \mathfrak{S}_w$. -/
noncomputable def lrCoeff (u v w : SymmInf) : R :=
  (schubertPolyBasis R).repr (schubertPoly R u * schubertPoly R v) w

/-- Definitional unfolding of `lrCoeff`. -/
lemma lrCoeff_def (u v w : SymmInf) :
    lrCoeff R u v w = (schubertPolyBasis R).repr (schubertPoly R u * schubertPoly R v) w :=
  (rfl)

/-- Characterization of `lrCoeff` via divided differences at the origin. -/
theorem lrCoeff_eq_constantCoeff_divDiff (u v w : SymmInf) :
    lrCoeff R u v w =
      MvPolynomial.constantCoeff (divDiff R w (schubertPoly R u * schubertPoly R v)) := by
  rw [lrCoeff_def, schubertPolyBasis_repr_apply, evalZero_eq_constantCoeff]

/-- Base change of `lrCoeff` from `ℤ` to any commutative ring `R`. -/
theorem lrCoeff_eq_algebraMap_int (u v w : SymmInf) :
    lrCoeff R u v w = algebraMap ℤ R (lrCoeff ℤ u v w) := by
  rw [lrCoeff_eq_constantCoeff_divDiff, lrCoeff_eq_constantCoeff_divDiff,
    ← map_schubertPoly (algebraMap ℤ R) u, ← map_schubertPoly (algebraMap ℤ R) v,
    ← map_mul, ← map_divDiff]
  simp [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_map]

/-- Degree condition on Littlewood–Richardson coefficients: if $c_{uv}^w \neq 0$, then
$\ell(w) = \ell(u) + \ell(v)$. -/
theorem coxeterLength_eq_add_of_lrCoeff_ne_zero {u v w : SymmInf}
    (h : lrCoeff R u v w ≠ 0) :
    coxeterLength w = coxeterLength u + coxeterLength v := by
  rw [lrCoeff_eq_constantCoeff_divDiff] at h
  have hhom : ((schubertPoly R u * schubertPoly R v : MvPolynomial ℕ R)).IsHomogeneous
      (coxeterLength u + coxeterLength v) :=
    (schubertPoly_isHomogeneous u).mul (schubertPoly_isHomogeneous v)
  obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
  by_contra hne
  by_cases hlt : coxeterLength u + coxeterLength v < coxeterLength w
  · rw [divDiff_eq_zero_of_totalDegree_lt
      (lt_of_le_of_lt hhom.totalDegree_le hlt), map_zero] at h
    exact h rfl
  · have hle : L.length ≤ coxeterLength u + coxeterLength v := by rw [hlen]; omega
    have hdeg := prod_adjNatDivDiff_isHomogeneous L _ _ hle hhom
    rw [← divDiff_eq_prod_of_reduced hprod hlen] at hdeg
    have h0 : MvPolynomial.constantCoeff (divDiff R w (schubertPoly R u * schubertPoly R v)) =
        0 := by
      rw [MvPolynomial.constantCoeff_eq]
      exact hdeg.coeff_eq_zero (by rw [hlen]; simp; omega)
    exact h h0

/-- Finite support of Littlewood–Richardson coefficients for fixed $u, v$. -/
theorem finite_support_lrCoeff (u v : SymmInf) :
    {w : SymmInf | lrCoeff R u v w ≠ 0}.Finite := by
  exact (((schubertPolyBasis R).repr
    (schubertPoly R u * schubertPoly R v)).support.finite_toSet).subset
      fun w hw ↦ Finsupp.mem_support_iff.mpr hw

/-- If $w \in S_n$ and $v \notin S_n$, then $c_{uv}^w = 0$. -/
theorem lrCoeff_eq_zero_of_mem_of_not_mem {n : ℕ} {u v w : SymmInf}
    (hw : w ∈ symmSubgroup n) (hv : v ∉ symmSubgroup n) :
    lrCoeff R u v w = 0 := by
  classical
  rw [lrCoeff_eq_constantCoeff_divDiff, mul_comm, ← evalZero_eq_constantCoeff,
    divDiff_mul_eq_sum hw, map_sum]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [map_mul, evalZero_divDiff_schubertPoly]
  have hne : v ≠ z.1 := fun heq ↦ hv (heq ▸ z.2)
  rw [ite_eq_right hne, zero_mul]

/-- Finite support of Littlewood–Richardson coefficients for fixed outer indices $u, w$. -/
theorem finite_support_lrCoeff_middle (u w : SymmInf) :
    {v : SymmInf | lrCoeff R u v w ≠ 0}.Finite := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  refine (Set.finite_range (Subtype.val : symmSubgroup n → SymmInf)).subset ?_
  intro v hv
  by_contra hnot
  have hnv : v ∉ symmSubgroup n := fun h ↦ hnot ⟨⟨v, h⟩, rfl⟩
  exact hv (lrCoeff_eq_zero_of_mem_of_not_mem hw hnv)

/-- Littlewood–Richardson expansion $\mathfrak{S}_u \cdot \mathfrak{S}_v =
\sum_w c_{uv}^w \mathfrak{S}_w$. -/
theorem schubertPoly_mul_eq_sum (u v : SymmInf) :
    schubertPoly R u * schubertPoly R v =
      ∑ w ∈ ((schubertPolyBasis R).repr (schubertPoly R u * schubertPoly R v)).support,
        lrCoeff R u v w • schubertPoly R w := by
  conv_lhs =>
    rw [← (schubertPolyBasis R).linearCombination_repr (schubertPoly R u * schubertPoly R v)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [lrCoeff_def, schubertPolyBasis_apply]

/-- Symmetry of Littlewood–Richardson coefficients $c_{uv}^w = c_{vu}^w$. -/
theorem lrCoeff_comm (u v w : SymmInf) : lrCoeff R u v w = lrCoeff R v u w := by
  rw [lrCoeff_def, mul_comm, ← lrCoeff_def]

/-- Normalization $c_{1, v}^w = \delta_{v, w}$. -/
theorem lrCoeff_one_left (v w : SymmInf) [Decidable (v = w)] :
    lrCoeff R 1 v w = if v = w then 1 else 0 := by
  rw [lrCoeff_eq_constantCoeff_divDiff, schubertPoly_one, one_mul,
    constantCoeff_divDiff_schubertPoly]

/-- Normalization $c_{u, 1}^w = \delta_{u, w}$. -/
theorem lrCoeff_one_right (u w : SymmInf) [Decidable (u = w)] :
    lrCoeff R u 1 w = if u = w then 1 else 0 := by
  rw [lrCoeff_comm, lrCoeff_one_left]

/-- Only finitely many exponent vectors `β` have nonzero coordinate along `w` in
`schubertPolyBasis R`. -/
theorem finite_support_schubertPolyBasis_repr_monomial (w : SymmInf) :
    {β : ℕ →₀ ℕ | (schubertPolyBasis R).repr (MvPolynomial.monomial β 1) w ≠ 0}.Finite := by
  classical
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  have hfin_box : {β : ℕ →₀ ℕ |
      (∀ i ∈ β.support, i < N) ∧ ∀ i : ℕ, β i ≤ coxeterLength w}.Finite := by
    let f : (Fin N → Fin (coxeterLength w + 1)) → (ℕ →₀ ℕ) :=
      fun g ↦ ∑ i : Fin N, Finsupp.single i.1 (g i).1
    refine (Set.finite_range f).subset fun β ⟨hsupp, hbd⟩ ↦ ?_
    refine ⟨fun i ↦ ⟨β i.1, Nat.lt_succ_of_le (hbd i.1)⟩, ?_⟩
    ext j
    simp only [f]
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hne
        have hne' : i.1 ≠ j := fun h ↦ hne (Fin.ext h)
        rw [ite_eq_right hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero (fun i _ ↦ by
          have hne' : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
          rw [ite_eq_right hne']),
        Finsupp.notMem_support_iff.mp (fun h ↦ hj (hsupp j h))]
  refine hfin_box.subset fun β hβ ↦ ?_
  rw [Set.mem_ofPred_eq, schubertPolyBasis_repr_apply, evalZero_eq_constantCoeff] at hβ
  have hdeg : β.sum (fun _ k ↦ k) = coxeterLength w := by
    by_contra hne
    by_cases hlt : β.sum (fun _ k ↦ k) < coxeterLength w
    · have htot : (MvPolynomial.monomial β (1 : R)).totalDegree < coxeterLength w := by
        calc (MvPolynomial.monomial β (1 : R)).totalDegree
            ≤ β.sum (fun _ k ↦ k) := MvPolynomial.totalDegree_monomial_le β 1
          _ < coxeterLength w := hlt
      rw [divDiff_eq_zero_of_totalDegree_lt htot, map_zero] at hβ
      exact hβ rfl
    · obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
      have hhom : (MvPolynomial.monomial β (1 : R)).IsHomogeneous (β.sum fun _ k ↦ k) :=
        MvPolynomial.isHomogeneous_monomial (1 : R) rfl
      have hle : L.length ≤ β.sum fun _ k ↦ k := by rw [hlen]; omega
      have hdeg_div := prod_adjNatDivDiff_isHomogeneous L _ _ hle hhom
      rw [← divDiff_eq_prod_of_reduced hprod hlen] at hdeg_div
      have h0 : MvPolynomial.constantCoeff (divDiff R w (MvPolynomial.monomial β 1)) = 0 := by
        rw [MvPolynomial.constantCoeff_eq]
        exact hdeg_div.coeff_eq_zero (by rw [hlen]; simp; omega)
      exact hβ h0
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
  · by_contra hnot
    have hNi : N ≤ i := Nat.le_of_not_lt hnot
    have hsplit : MvPolynomial.monomial β (1 : R) =
        (MvPolynomial.X i ^ β i) * MvPolynomial.monomial (β.erase i) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm, Finsupp.erase_add_single]
    rw [hsplit, divDiff_mul_of_vars_ge hw (fun j hj ↦ by
      have hji := Finset.mem_singleton.mp (by
        have := MvPolynomial.vars_pow (MvPolynomial.X i : MvPolynomial ℕ R) (β i) hj
        rcases subsingleton_or_nontrivial R with _ | _
        · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ℕ R) 0, MvPolynomial.vars_0]
            at this
          exact False.elim (Finset.notMem_empty j this)
        · rwa [MvPolynomial.vars_X] at this)
      exact hji ▸ hNi), map_mul, map_pow, MvPolynomial.constantCoeff_X,
      zero_pow (Finsupp.mem_support_iff.mp hi), zero_mul] at hβ
    exact hβ rfl
  · rw [← hdeg]
    exact Finsupp.le_degree i β

end SchubertPolynomials

end Papers.arxiv_2311_18099
