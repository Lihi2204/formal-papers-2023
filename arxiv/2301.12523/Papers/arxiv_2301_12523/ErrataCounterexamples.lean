module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2301_12523.AlgorithmAndGSIC
public import Papers.arxiv_2301_12523.GabidulinRgss

import Mathlib.GroupTheory.PGroup

/-!
# Compiled-Source Counterexamples

This module provides compiling Lean 4 counterexamples over genuine Galois field extensions under
standard Lean axioms for four compiled statements in Ndiaye--Kidoudou--Kalachi (*Generalized
Subspace Subcodes in the Rank Metric*, `arXiv:2301.12523v2`) whose literal compiled forms omit a
common ambient-subspace hypothesis or contain a reversed inequality or basis-dependent matrix power
formula (an additional discrepancy, on the puncturing minimum-distance bound in Section 2.2, lines
195–199, is proved in `Preliminaries.exists_hammingMinDist_lt_hammingMinDist_puncture_compl`):

1. `exists_natCard_rgssCode_gabidulin_gt_upper_bound` (Section 4.2, Theorem `\ref{bounds}`,
   lines 601–612): over $F = \mathbb{F}_2$ and $L = \mathbb{F}_8$ ($m = 3$), taking $n = 3$,
   $k = 2$, $d = 2$, and three $2$-dimensional subspaces $V_i = h_i^{-1} U$ ($s_i = 2$,
   $\max_i s_i = 2 = d$, $\sum_i s_i = 6 > 3 = m(n - k)$, satisfying all stated hypotheses of
   Theorem `\ref{bounds}`), the syndrome map $\prod_i V_i \to U$ has kernel of
   $\mathbb{F}_2$-dimension at least $4$, so
   $|\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))| \ge 16 > 8 = 2^{3(2 - 2 + 1)}$. This confirms
   that the upper bound $q^{m(s - d + 1)}$ requires the ambient containment
   $V_i \le \mathrm{span}_F(\beta_1, \dots, \beta_s)$ used in the proof of Lemma `\ref{unique}`
   (lines 557–560) and in Section 5 (line 655).
2. `exists_not_injective_rgssCode_into_parentGabidulinCode` (Section 4.2, Lemma `\ref{unique}`,
   lines 550–555): on the same $\mathbb{F}_8/\mathbb{F}_2$ instance, every $2$-dimensional
   parent Gabidulin code $\mathcal{B}_W$ has cardinality
   $8 < 16 \le |\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))|$, so no injective map from
   $\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))$ into $\mathcal{B}_W$ exists without the common
   ambient containment hypothesis $V_i \le \mathrm{span}_F(\beta_1, \dots, \beta_s)$.
3. `exists_rankMinDist_parentCode_lt_rgssCode` (Section 5, line 671): over $F = \mathbb{F}_2$ and
   $L = \mathbb{F}_{64}$ ($m = 6$), taking $n = 3$, $k = 2$, $d = 2$, and $V_0 = V_1 = V_2 = K \cong
   \mathbb{F}_8$ ($s = 3$), there exists a $[3, 2, 2]$-Gabidulin code $\mathrm{Gab}_2(\mathbf{g})$
   whose RGSS code is nonzero and has minimum rank distance `3`, strictly larger than the parent
   code's minimum rank distance `2`. This shows that the inequality goes in the direction
   $d_R(P_{\mathrm{RGSS}_W}) \le d_R(\mathrm{RGSS}_W)$ proved in
   `rankMinDist_parentGabidulinCode_le_rgssCode`.
4. `exists_not_isGeneratorMatrix_blockPow_gabidulin` (Section 4.2, Proposition, lines 621–623):
   over $F = \mathbb{F}_2$ and $L = \mathbb{F}_8$ ($m = 3$), taking $n = 3$, $k = 2$, basis
   $B = (1, \alpha, \alpha^2)$ with $\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$, support
   $\mathbf{g} = B$, and bases $B_0 = B$, $B_1 = (\alpha, 1, \alpha^2)$, $B_2 = B$, the literal
   block-power matrix $((\mathbf{M}_{g_j}^{2^i}))_{0 \le i < 2, 0 \le j < 3}$ has row `(1, 0)`
   expanding the non-codeword $(1, \alpha, \alpha^4) \notin \mathrm{Gab}_2(\mathbf{g})$, so it is
   not a generator matrix of `expandedCode (gabidulinCode F g 2) B_j`.
-/

public section

namespace Papers.arxiv_2301_12523

open TauCeti

section Counterexamples

/-! ### 1. Counterexamples to Unguarded Theorem `\ref{bounds}` and Lemma `\ref{unique}` -/

/-- **Counterexample to unguarded upper bound in Theorem `\ref{bounds}` (Section 4.2, lines
601–612)**: over $F = \mathbb{F}_2$ and $L = \mathbb{F}_8$ ($m = 3$), with $n = 3$, $k = 2$,
$d = 2$ and three $2$-dimensional subspaces $V_0, V_1, V_2 \le \mathbb{F}_8$ satisfying
`∀ i, Module.finrank F (V i) = 2` (so $\max_i s_i = 2 = d$) and
`Module.finrank F L * (3 - 2) < ∑ i, Module.finrank F (V i)` ($3 < 6$, every hypothesis of Theorem
`\ref{bounds}` holds), there exists a $[3, 2, 2]$-Gabidulin code $\mathrm{Gab}_2(\mathbf{g})$ with
$|\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))| \ge 16 > 8 = 2^{3(2 - (3 - 2))}$. -/
theorem exists_natCard_rgssCode_gabidulin_gt_upper_bound :
    ∃ (g : Fin 3 → GaloisField 2 3) (V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 3)),
      LinearIndependent (ZMod 2) g ∧
      (∀ i, Module.finrank (ZMod 2) (V i) = 2) ∧
      Module.finrank (ZMod 2) (GaloisField 2 3) * (3 - 2) <
        ∑ i : Fin 3, Module.finrank (ZMod 2) (V i) ∧
      Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (GaloisField 2 3) * (2 - (3 - 2))) <
        Nat.card (rgssCode (gabidulinCode (ZMod 2) g 2) V) := by
  let F := ZMod 2
  let L := GaloisField 2 3
  have hm : Module.finrank F L = 3 :=
    @GaloisField.finrank 2 ⟨Nat.prime_two⟩ 3 (by norm_num : (3 : ℕ) ≠ 0)
  let B : Module.Basis (Fin 3) F L :=
    (Module.finBasis F L).reindex (Fintype.equivFinOfCardEq (by simp [hm]))
  let h : Fin 3 → L := fun i ↦ B i
  have hh_li : LinearIndependent F h := B.linearIndependent
  have hh_ne : ∀ i : Fin 3, h i ≠ 0 := fun i ↦ B.ne_zero i
  obtain ⟨g, hg_li, hdual_eq, _⟩ :=
    exists_gabidulin_parityCheckMat F hh_li (by omega : 1 ≤ 1) (by omega : 1 < 3)
  have hdual_dual :
      (gabidulinCode F g 2).IsParityCheckMatrix (gabidulinGenMat F h (3 - 2)) := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual]
    have hsymm := Submodule.euclideanDual_euclideanDual (gabidulinCode F h 1)
    have hH_eq : (gabidulinCode F h 1).euclideanDual = gabidulinCode F g 2 := by
      simpa using hdual_eq
    rw [← hH_eq, hsymm]
    exact isGeneratorMatrix_gabidulinGenMat F h 1
  let U : Submodule F L := Submodule.span F (Set.range ![B 0, B 1])
  have hU_li : LinearIndependent F ![B 0, B 1] := by
    have hsub : LinearIndependent F (B ∘ (Fin.castLE (by omega : 2 ≤ 3))) :=
      B.linearIndependent.comp _ (Fin.castLE_injective (by omega : 2 ≤ 3))
    convert hsub using 1
    ext i; fin_cases i <;> rfl
  have hdimU : Module.finrank F U = 2 := by
    simpa [U, Fintype.card_fin] using finrank_span_eq_card hU_li
  let mulInv : Fin 3 → (L ≃ₗ[F] L) := fun i ↦
    { toFun := fun x ↦ (h i)⁻¹ * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun a x ↦ by simp [Algebra.smul_def]; ring
      invFun := fun x ↦ h i * x
      left_inv := fun x ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hh_ne i), one_mul]
      right_inv := fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hh_ne i), one_mul] }
  let V : Fin 3 → Submodule F L := fun i ↦ U.map (mulInv i).toLinearMap
  have hdimV : ∀ i : Fin 3, Module.finrank F (V i) = 2 := fun i ↦ by
    rw [LinearEquiv.finrank_map_eq (mulInv i), hdimU]
  have hsum_gt : Module.finrank F L * (3 - 2) < ∑ i : Fin 3, Module.finrank F (V i) := by
    simp [hm, hdimV]
  let W : Submodule F (Fin 3 → L) := Submodule.pi Set.univ fun i ↦ V i
  let σ : W →ₗ[F] U :=
    { toFun := fun c ↦
        ⟨∑ i : Fin 3, h i * c.1 i, Submodule.sum_mem U fun i _ ↦ by
          obtain ⟨u, huU, hcu⟩ := (Submodule.mem_map).mp (Submodule.mem_pi.mp c.2 i trivial)
          have hhi : h i * c.1 i = u := by
            rw [← hcu]
            exact (mulInv i).left_inv u
          rwa [hhi]⟩
      map_add' := fun c₁ c₂ ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hdimW : Module.finrank F W = 6 := by
    let e : W ≃ₗ[F] ∀ i : Fin 3, V i :=
      { toFun := fun c i ↦ ⟨c.1 i, Submodule.mem_pi.mp c.2 i trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, Submodule.mem_pi.mpr fun i _ ↦ (f i).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    simp [hdimV]
  have hker_ge : 4 ≤ Module.finrank F (LinearMap.ker σ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker σ
    have hrg_le : Module.finrank F (LinearMap.range σ) ≤ Module.finrank F U :=
      Submodule.finrank_le (LinearMap.range σ)
    omega
  have hker_le_rgss :
      (LinearMap.ker σ).map W.subtype ≤ rgssCode (gabidulinCode F g 2) V := by
    rintro _ ⟨c, hc_ker, rfl⟩
    rw [mem_rgssCode_iff]
    refine ⟨?_, fun i ↦ Submodule.mem_pi.mp c.2 i trivial⟩
    rw [LinearCode.isParityCheckMatrix_iff_mem.mp hdual_dual]
    ext r
    fin_cases r
    have h0 : ∑ i : Fin 3, h i * c.1 i = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc_ker)
    simpa [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow] using h0
  have hdim_rgss : 4 ≤ Module.finrank F (rgssCode (gabidulinCode F g 2) V) := by
    calc 4 ≤ Module.finrank F (LinearMap.ker σ) := hker_ge
      _ = Module.finrank F ((LinearMap.ker σ).map W.subtype) :=
          (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
            (LinearMap.ker σ)).finrank_eq
      _ ≤ Module.finrank F (rgssCode (gabidulinCode F g 2) V) :=
          Submodule.finrank_mono hker_le_rgss
  refine ⟨g, V, hg_li, hdimV, hsum_gt, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := F) (V := rgssCode (gabidulinCode F g 2) V)]
  have hcardF : Nat.card F = 2 := by simp [F]
  rw [hm, hcardF]
  calc 2 ^ (3 * (2 - (3 - 2))) = 2 ^ 3 := by norm_num
    _ < 2 ^ 4 := by norm_num
    _ ≤ 2 ^ Module.finrank F (rgssCode (gabidulinCode F g 2) V) :=
        Nat.pow_le_pow_right (by norm_num) hdim_rgss

/-- **Counterexample to unguarded Lemma `\ref{unique}` (Section 4.2, lines 550–555)**: on the
same $\mathbb{F}_8 / \mathbb{F}_2$ instance as `exists_natCard_rgssCode_gabidulin_gt_upper_bound`
($n = 3$, $k = 2$, $d = 2$, $s = \max_i s_i = 2$, $\sum_i s_i = 6 > 3 = m(n - k)$), for every
$\mathbb{F}_2$-linearly independent pair $\beta : \mathrm{Fin}\,2 \to \mathbb{F}_8$, the parent
Gabidulin code $\mathcal{B}_W$ has cardinality $8$, strictly smaller than
$|\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))| > 8$, so no injective map from
$\mathrm{RGSS}_W(\mathrm{Gab}_2(\mathbf{g}))$ into $\mathcal{B}_W$ exists without the common
ambient containment hypothesis $V_i \le \mathrm{span}_F(\beta_1, \dots, \beta_s)$. -/
theorem exists_not_injective_rgssCode_into_parentGabidulinCode :
    ∃ (g : Fin 3 → GaloisField 2 3) (V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 3)),
      LinearIndependent (ZMod 2) g ∧
      (∀ i, Module.finrank (ZMod 2) (V i) = 2) ∧
      Module.finrank (ZMod 2) (GaloisField 2 3) * (3 - 2) <
        ∑ i : Fin 3, Module.finrank (ZMod 2) (V i) ∧
      ∀ (β : Fin 2 → GaloisField 2 3), LinearIndependent (ZMod 2) β →
        ¬ ∃ f : rgssCode (gabidulinCode (ZMod 2) g 2) V →
          parentGabidulinCode (ZMod 2) β 2, Function.Injective f := by
  obtain ⟨g, V, hg_li, hdimV, hsum_gt, hcard_gt⟩ :=
    exists_natCard_rgssCode_gabidulin_gt_upper_bound
  refine ⟨g, V, hg_li, hdimV, hsum_gt, fun β hβ ⟨f, hf⟩ ↦ ?_⟩
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    @GaloisField.finrank 2 ⟨Nat.prime_two⟩ 3 (by norm_num : (3 : ℕ) ≠ 0)
  have hcard_parent :
      Nat.card (parentGabidulinCode (ZMod 2) β 2) =
        Nat.card (ZMod 2) ^ (Module.finrank (ZMod 2) (GaloisField 2 3) * (2 - (3 - 2))) := by
    have hd1 : (1 : ℕ) ≤ 2 := by omega
    have hds : 2 - 1 ≤ 2 := by omega
    simpa [hm] using natCard_parentGabidulinCode (ZMod 2) hβ hd1 hds
  have hle :
      Nat.card (rgssCode (gabidulinCode (ZMod 2) g 2) V) ≤
        Nat.card (parentGabidulinCode (ZMod 2) β 2) :=
    Nat.card_le_card_of_injective f hf
  omega

/-! ### 2. Counterexample to Reversed Minimum-Distance Inequality in Section 5 -/

private lemma exists_rankMinDist_parentCode_lt_rgssCode_of_finrank
    (L : Type) [Field L] [Algebra (ZMod 2) L] [FiniteDimensional (ZMod 2) L]
    (hm : Module.finrank (ZMod 2) L = 6) :
    ∃ (g : Fin 3 → L) (β : Fin 3 → L) (V : Fin 3 → Submodule (ZMod 2) L),
      LinearIndependent (ZMod 2) g ∧
      LinearIndependent (ZMod 2) β ∧
      (∀ i, V i = Submodule.span (ZMod 2) (Set.range β)) ∧
      rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥ ∧
      RankMetric.rankMinDist (ZMod 2) L (parentGabidulinCode (ZMod 2) β 2) <
        setRankMinDist (ZMod 2) L (rgssCode (gabidulinCode (ZMod 2) g 2) V : Set (Fin 3 → L)) := by
  classical
  let F := ZMod 2
  have hcharL : CharP L 2 :=
    ((algebraMap F L).charP_iff (algebraMap F L).injective 2).mp (inferInstance : CharP (ZMod 2) 2)
  have hfinL : Finite L :=
    Finite.of_equiv _ (Module.finBasis (ZMod 2) L).equivFun.toEquiv.symm
  have : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = 64 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L), hm,
      Nat.card_zmod]
    norm_num
  have hcardUnits : Fintype.card Lˣ = 63 := by
    rw [Fintype.card_units L, hcardL]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨u, hu7⟩ := exists_prime_orderOf_dvd_card 7 (by omega : 7 ∣ Fintype.card Lˣ)
  let α : L := u.1
  have hα7 : α ^ 7 = 1 := by
    have hu_pow : u ^ 7 = 1 := hu7 ▸ pow_orderOf_eq_one u
    exact congrArg Units.val hu_pow
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    rw [hu1, orderOf_one] at hu7
    omega
  have hα8 : α ^ 8 = α := by
    calc α ^ 8 = α ^ 7 * α := by ring
      _ = α := by rw [hα7, one_mul]
  let K : Subalgebra F L :=
    { carrier := {x : L | x ^ 8 = x}
      mul_mem' := fun {a b} ha hb ↦ by dsimp at *; rw [mul_pow, ha, hb]
      one_mem' := one_pow 8
      add_mem' := fun {a b} ha hb ↦ by
        dsimp at *
        have h8 : (a + b) ^ 8 = a ^ 8 + b ^ 8 := by
          simpa using add_pow_char_pow a b 2 3
        rw [h8, ha, hb]
      zero_mem' := zero_pow (by norm_num)
      algebraMap_mem' := fun c ↦ by
        fin_cases c
        · change (algebraMap (ZMod 2) L 0) ^ 8 = algebraMap (ZMod 2) L 0
          rw [map_zero, zero_pow (by norm_num)]
        · change (algebraMap (ZMod 2) L 1) ^ 8 = algebraMap (ZMod 2) L 1
          rw [map_one, one_pow] }
  have hK_inv : ∀ {x : L}, x ∈ K → x ≠ 0 → x⁻¹ ∈ K := by
    intro x hx hx0
    change (x⁻¹) ^ 8 = x⁻¹
    calc (x⁻¹) ^ 8 = (x ^ 8)⁻¹ := inv_pow x 8
      _ = x⁻¹ := by rw [hx]
  have hK_card_le : Nat.card K ≤ 8 := by
    let P : Polynomial L := Polynomial.X ^ 8 - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hdeg8 : P.natDegree = 8 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      rw [hdeg8, Polynomial.natDegree_zero] at hdeg
      omega
    let rootsFinset : Finset L := P.roots.toFinset
    let f : K → rootsFinset := fun x ↦
      ⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        have hx8 : x.1 ^ 8 = x.1 := x.2
        simp [P, Polynomial.IsRoot, hx8]))⟩
    have hinj : Function.Injective f := fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)
    calc Nat.card K ≤ Nat.card rootsFinset := Nat.card_le_card_of_injective f hinj
      _ = rootsFinset.card := by
          rw [@Nat.card_eq_fintype_card rootsFinset (Finset.fintypeCoeSort rootsFinset),
            Fintype.card_coe]
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ = 8 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have hK_card_ge : 8 ≤ Nat.card K := by
    let vals : Fin 8 → K := fun j ↦
      if hj : j.val = 0 then 0 else ⟨α ^ (j.val - 1), by
        change (α ^ (j.val - 1)) ^ 8 = α ^ (j.val - 1)
        rw [← pow_mul, mul_comm, pow_mul, hα8]⟩
    have hinj : Function.Injective vals := by
      intro i j hij
      dsimp only [vals] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd (congrArg Subtype.val hij).symm (pow_ne_zero _ u.ne_zero)
      · exact absurd (congrArg Subtype.val hij) (pow_ne_zero _ u.ne_zero)
      · have hu_eq : u ^ (i.val - 1) = u ^ (j.val - 1) :=
          Units.ext (by simpa [α] using congrArg Subtype.val hij)
        have hmod := (pow_eq_pow_iff_modEq (x := u)).mp hu_eq
        rw [hu7] at hmod
        have hlt1 : i.val - 1 < 7 := by omega
        have hlt2 : j.val - 1 < 7 := by omega
        have heq_sub : i.val - 1 = j.val - 1 := by
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact Fin.ext (by omega)
    simpa using Nat.card_le_card_of_injective vals hinj
  have hK_card : Nat.card K = 8 := le_antisymm hK_card_le hK_card_ge
  have hK_finrank : Module.finrank F K = 3 := by
    have hpow := Module.natCard_eq_pow_finrank (K := F) (V := K)
    rw [hK_card, Nat.card_zmod] at hpow
    have : 2 ^ 3 = 2 ^ Module.finrank F K := by omega
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) this.symm
  let β : Fin 3 → L := ![1, α, α ^ 2]
  have hβ_mem : ∀ r : Fin 3, β r ∈ K := by
    intro r
    fin_cases r
    · exact K.one_mem
    · exact hα8
    · simpa [β, sq] using K.mul_mem hα8 hα8
  have hchar2 : ∀ x : L, x + x = 0 := fun x ↦ by
    have h2 : (2 : F) = 0 := rfl
    calc x + x = (2 : F) • x := (two_smul F x).symm
      _ = 0 := by rw [h2, zero_smul]
  have hβ_li : LinearIndependent F β := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : a 0 • (1 : L) + a 1 • α + a 2 • α ^ 2 = 0 := by
      simpa [β, Fin.sum_univ_three] using ha
    have ha2 : a 2 = 0 := by
      by_contra ha2_nz
      have ha2_eq1 : a 2 = 1 := by
        generalize a 2 = x at ha2_nz ⊢
        fin_cases x
        · exact absurd rfl ha2_nz
        · rfl
      rw [ha2_eq1, one_smul] at ha'
      have hα_case : (a 0 = 0 ∧ a 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0) ∨
          (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 1 ∧ a 1 = 1) := by
        have hz : ∀ x y : ZMod 2, (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨
            (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) := by decide
        exact hz (a 0) (a 1)
      rcases hα_case with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at ha'
        exact pow_ne_zero 2 u.ne_zero ha'
      · rw [h0, h1, one_smul, zero_smul, add_zero] at ha'
        have hsq : (α + 1) ^ 2 = 0 := by
          calc (α + 1) ^ 2 = 1 + α ^ 2 + (α + α) := by ring
            _ = 0 := by rw [ha', hchar2, add_zero]
        have h10 : α + 1 = 0 := eq_zero_of_pow_eq_zero hsq
        exact hα_ne1 (by
          calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
            _ = 1 := by rw [h10, zero_add])
      · rw [h0, h1, zero_smul, one_smul, zero_add] at ha'
        have hfac : α * (α + 1) = 0 := by linear_combination ha'
        rcases mul_eq_zero.mp hfac with hα0 | h10
        · exact u.ne_zero hα0
        · exact hα_ne1 (by
            calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
              _ = 1 := by rw [h10, zero_add])
      · rw [h0, h1, one_smul, one_smul] at ha'
        have hα3 : α ^ 3 = 1 := by
          have h13 : α ^ 3 + 1 = 0 := by
            calc α ^ 3 + 1 = (α + 1) * (1 + α + α ^ 2) - (α ^ 2 + α ^ 2) - (α + α) := by ring
              _ = 0 := by rw [ha', mul_zero, hchar2, hchar2, sub_zero, sub_zero]
          calc α ^ 3 = (α ^ 3 + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
            _ = 1 := by rw [h13, zero_add]
        have hα1 : α = 1 := by
          calc α = α * (α ^ 3) ^ 2 := by rw [hα3, one_pow, mul_one]
            _ = α ^ 7 := by ring
            _ = 1 := hα7
        exact hα_ne1 hα1
    rw [ha2, zero_smul, add_zero] at ha'
    have ha1 : a 1 = 0 := by
      by_contra ha1_nz
      have ha1_eq1 : a 1 = 1 := by
        generalize a 1 = x at ha1_nz ⊢
        fin_cases x
        · exact absurd rfl ha1_nz
        · rfl
      rw [ha1_eq1, one_smul] at ha'
      by_cases ha0 : a 0 = 0
      · rw [ha0, zero_smul, zero_add] at ha'; exact absurd ha' u.ne_zero
      · have ha0_eq1 : a 0 = 1 := by
          generalize a 0 = x₀ at ha0 ⊢
          dsimp only [F] at x₀ ha0 ⊢
          fin_cases x₀
          · exact absurd rfl ha0
          · rfl
        rw [ha0_eq1, one_smul] at ha'
        exact hα_ne1 (by
          calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, hchar2, add_zero]
            _ = 1 := by rw [ha', zero_add])
    rw [ha1, zero_smul, add_zero] at ha'
    have ha0 : a 0 = 0 := by
      by_contra ha0_nz
      have ha0_eq1 : a 0 = 1 := by
        generalize a 0 = x₀ at ha0_nz ⊢
        dsimp only [F] at x₀ ha0_nz ⊢
        fin_cases x₀
        · exact absurd rfl ha0_nz
        · rfl
      rw [ha0_eq1, one_smul] at ha'
      exact one_ne_zero ha'
    intro r
    fin_cases r <;> assumption
  have hK_eq_span : K.toSubmodule = Submodule.span F (Set.range β) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      by_contra hnot
      have hspan_le : Submodule.span F (Set.range β) ≤ K.toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        exact hβ_mem r
      have hlt :
          Module.finrank F (Submodule.span F (Set.range β)) < Module.finrank F K.toSubmodule :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hspan_le fun heq ↦ hnot (heq ▸ hx))
      rw [finrank_span_eq_card hβ_li, Fintype.card_fin] at hlt
      change 3 < Module.finrank F K at hlt
      omega
    · rw [finrank_span_eq_card hβ_li, Fintype.card_fin]
      exact hK_finrank
  have hK_lt_top : K.toSubmodule < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfin := congrArg (fun S : Submodule F L ↦ Module.finrank F S) htop
    rw [finrank_top, hm] at hfin
    change Module.finrank F K = 6 at hfin
    omega
  obtain ⟨ω, _, hω_not⟩ := IsConcreteLE.exists_of_lt hK_lt_top
  have hω_indep : ∀ c d : L, c ∈ K → d ∈ K → c + d * ω = 0 → c = 0 ∧ d = 0 := by
    intro c d hc hd hcd
    by_cases hd0 : d = 0
    · subst hd0; simp only [zero_mul, add_zero] at hcd; exact ⟨hcd, rfl⟩
    · exfalso
      apply hω_not
      have hω_eq : ω = -(c * d⁻¹) := by
        have h1 : d * ω = -c := eq_neg_of_add_eq_zero_right hcd
        calc ω = d⁻¹ * (d * ω) := by rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
          _ = -(c * d⁻¹) := by rw [h1]; ring
      rw [hω_eq]
      exact K.neg_mem (K.mul_mem hc (hK_inv hd hd0))
  have hminpoly : α ^ 3 = α + 1 ∨ α ^ 3 = α ^ 2 + 1 := by
    have h2L : (2 : L) = 0 := by
      calc (2 : L) = (1 : L) + 1 := one_add_one_eq_two.symm
        _ = 0 := hchar2 1
    have hprod : (α + 1) * (α ^ 3 + α + 1) * (α ^ 3 + α ^ 2 + 1) = 0 := by
      linear_combination (α ^ 6 + α ^ 5 + 2 * α ^ 4 + 2 * α ^ 3 + α ^ 2 + α + 1) * h2L + hα7
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exfalso
        apply hα_ne1
        calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
          _ = 1 := by rw [h1, zero_add]
      · left
        calc α ^ 3 = (α ^ 3 + α + 1) + (α + 1) := by
              linear_combination -(hchar2 α) - hchar2 1
          _ = α + 1 := by rw [h2, zero_add]
    · right
      calc α ^ 3 = (α ^ 3 + α ^ 2 + 1) + (α ^ 2 + 1) := by
            linear_combination -(hchar2 (α ^ 2)) - hchar2 1
        _ = α ^ 2 + 1 := by rw [h3, zero_add]
  have hα2_mem : α ^ 2 ∈ K := by simpa [sq] using K.mul_mem hα8 hα8
  have hexists_hw :
      ∃ (h w₀ : Fin 3 → L), LinearIndependent F h ∧
        (∀ i : Fin 3, w₀ i ∈ K) ∧
        Submodule.span F (Set.range w₀) = Submodule.span F (Set.range β) ∧
        h 0 * w₀ 0 + h 1 * w₀ 1 + h 2 * w₀ 2 = 0 ∧
        (∀ c : Fin 3 → L, (∀ i, c i ∈ K) → h 0 * c 0 + h 1 * c 1 + h 2 * c 2 = 0 →
          c = c 2 • w₀) := by
    rcases hminpoly with hcase | hcase
    · have hcase0 : α ^ 3 + α + 1 = 0 := by
        calc α ^ 3 + α + 1 = (α + 1) + (α + 1) := by rw [hcase]; ring
          _ = 0 := hchar2 _
      refine ⟨![1, α + ω, 1 + α ^ 2 * ω], ![α, α ^ 2, 1], ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha' : a 0 • (1 : L) + a 1 • (α + ω) + a 2 • (1 + α ^ 2 * ω) = 0 := by
          simpa [Fin.sum_univ_three] using ha
        have hdecomp : (a 0 • (1 : L) + a 1 • α + a 2 • (1 : L)) +
            (a 1 • (1 : L) + a 2 • α ^ 2) * ω = 0 := by
          simp only [Algebra.smul_def] at ha' ⊢
          linear_combination ha'
        obtain ⟨h1, h2⟩ := hω_indep _ _
          (K.add_mem (K.add_mem (K.smul_mem K.one_mem _) (K.smul_mem hα8 _))
            (K.smul_mem K.one_mem _))
          (K.add_mem (K.smul_mem K.one_mem _) (K.smul_mem hα2_mem _))
          hdecomp
        have ha12 := Fintype.linearIndependent_iff.mp hβ_li ![a 1, 0, a 2]
          (by simpa [β, Fin.sum_univ_three] using h2)
        have ha1 : a 1 = 0 := ha12 0
        have ha2 : a 2 = 0 := ha12 2
        rw [ha1, ha2, zero_smul, zero_smul, add_zero, add_zero] at h1
        have ha0 : a 0 = 0 := by
          by_contra ha0_nz
          have ha0_eq1 : a 0 = 1 := by
            generalize a 0 = x₀ at ha0_nz ⊢
            dsimp only [F] at x₀ ha0_nz ⊢
            fin_cases x₀
            · exact absurd rfl ha0_nz
            · rfl
          rw [ha0_eq1, one_smul] at h1
          exact one_ne_zero h1
        intro r; fin_cases r <;> assumption
      · intro i
        fin_cases i
        · exact hα8
        · exact hα2_mem
        · exact K.one_mem
      · apply le_antisymm <;> rw [Submodule.span_le]
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Submodule.subset_span ⟨1, rfl⟩
          · exact Submodule.subset_span ⟨2, rfl⟩
          · exact Submodule.subset_span ⟨0, rfl⟩
        · rintro _ ⟨r, rfl⟩
          fin_cases r
          · exact Submodule.subset_span ⟨2, rfl⟩
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
      · change 1 * α + (α + ω) * α ^ 2 + (1 + α ^ 2 * ω) * 1 = 0
        calc 1 * α + (α + ω) * α ^ 2 + (1 + α ^ 2 * ω) * 1
            = (α ^ 3 + α + 1) + (α ^ 2 * ω + α ^ 2 * ω) := by ring
          _ = 0 := by rw [hcase0, hchar2, zero_add]
      · intro c hcK horth
        change 1 * c 0 + (α + ω) * c 1 + (1 + α ^ 2 * ω) * c 2 = 0 at horth
        have hdecomp : (c 0 + α * c 1 + c 2) + (c 1 + α ^ 2 * c 2) * ω = 0 := by
          linear_combination horth
        obtain ⟨h1, h2⟩ := hω_indep _ _
          (K.add_mem (K.add_mem (hcK 0) (K.mul_mem hα8 (hcK 1))) (hcK 2))
          (K.add_mem (hcK 1) (K.mul_mem hα2_mem (hcK 2)))
          hdecomp
        have hc1 : c 1 = c 2 * α ^ 2 := by
          calc c 1 = (c 1 + α ^ 2 * c 2) + α ^ 2 * c 2 := by
                rw [add_assoc, hchar2, add_zero]
            _ = c 2 * α ^ 2 := by rw [h2, zero_add, mul_comm]
        have hc0 : c 0 = c 2 * α := by
          have hid :
              c 0 + c 2 * α + (α * c 1 + α * c 1) +
                  (c 2 * α ^ 3 + c 2 * α ^ 3) + (c 2 + c 2) =
                (c 0 + α * c 1 + c 2) + (α * c 1 + c 2 * α ^ 3) + c 2 * (α ^ 3 + α + 1) := by
            ring
          simp only [hchar2, add_zero, h1, hcase0, mul_zero, zero_add] at hid
          have hsum : c 0 + c 2 * α = 0 := by
            calc c 0 + c 2 * α = α * (c 2 * α ^ 2) + c 2 * α ^ 3 := by
                  simpa [hc1] using hid
              _ = c 2 * α ^ 3 + c 2 * α ^ 3 := by ring
              _ = 0 := hchar2 _
          calc c 0 = (c 0 + c 2 * α) + c 2 * α := by rw [add_assoc, hchar2, add_zero]
            _ = c 2 * α := by rw [hsum, zero_add]
        ext i
        fin_cases i <;> simp [hc0, hc1, smul_eq_mul]
    · have hcase0 : α ^ 3 + α ^ 2 + 1 = 0 := by
        calc α ^ 3 + α ^ 2 + 1 = (α ^ 2 + 1) + (α ^ 2 + 1) := by rw [hcase]; ring
          _ = 0 := hchar2 _
      refine ⟨![1, α ^ 2 + ω, 1 + α * ω], ![α ^ 2, α, 1], ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha' : a 0 • (1 : L) + a 1 • (α ^ 2 + ω) + a 2 • (1 + α * ω) = 0 := by
          simpa [Fin.sum_univ_three] using ha
        have hdecomp : (a 0 • (1 : L) + a 1 • α ^ 2 + a 2 • (1 : L)) +
            (a 1 • (1 : L) + a 2 • α) * ω = 0 := by
          simp only [Algebra.smul_def] at ha' ⊢
          linear_combination ha'
        obtain ⟨h1, h2⟩ := hω_indep _ _
          (K.add_mem (K.add_mem (K.smul_mem K.one_mem _) (K.smul_mem hα2_mem _))
            (K.smul_mem K.one_mem _))
          (K.add_mem (K.smul_mem K.one_mem _) (K.smul_mem hα8 _))
          hdecomp
        have ha12 := Fintype.linearIndependent_iff.mp hβ_li ![a 1, a 2, 0]
          (by simpa [β, Fin.sum_univ_three] using h2)
        have ha1 : a 1 = 0 := ha12 0
        have ha2 : a 2 = 0 := ha12 1
        rw [ha1, ha2, zero_smul, zero_smul, add_zero, add_zero] at h1
        have ha0 : a 0 = 0 := by
          by_contra ha0_nz
          have ha0_eq1 : a 0 = 1 := by
            generalize a 0 = x₀ at ha0_nz ⊢
            dsimp only [F] at x₀ ha0_nz ⊢
            fin_cases x₀
            · exact absurd rfl ha0_nz
            · rfl
          rw [ha0_eq1, one_smul] at h1
          exact one_ne_zero h1
        intro r; fin_cases r <;> assumption
      · intro i
        fin_cases i
        · exact hα2_mem
        · exact hα8
        · exact K.one_mem
      · apply le_antisymm <;> rw [Submodule.span_le]
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Submodule.subset_span ⟨2, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
          · exact Submodule.subset_span ⟨0, rfl⟩
        · rintro _ ⟨r, rfl⟩
          fin_cases r
          · exact Submodule.subset_span ⟨2, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
          · exact Submodule.subset_span ⟨0, rfl⟩
      · change 1 * α ^ 2 + (α ^ 2 + ω) * α + (1 + α * ω) * 1 = 0
        calc 1 * α ^ 2 + (α ^ 2 + ω) * α + (1 + α * ω) * 1
            = (α ^ 3 + α ^ 2 + 1) + (α * ω + α * ω) := by ring
          _ = 0 := by rw [hcase0, hchar2, zero_add]
      · intro c hcK horth
        change 1 * c 0 + (α ^ 2 + ω) * c 1 + (1 + α * ω) * c 2 = 0 at horth
        have hdecomp : (c 0 + α ^ 2 * c 1 + c 2) + (c 1 + α * c 2) * ω = 0 := by
          linear_combination horth
        obtain ⟨h1, h2⟩ := hω_indep _ _
          (K.add_mem (K.add_mem (hcK 0) (K.mul_mem hα2_mem (hcK 1))) (hcK 2))
          (K.add_mem (hcK 1) (K.mul_mem hα8 (hcK 2)))
          hdecomp
        have hc1 : c 1 = c 2 * α := by
          calc c 1 = (c 1 + α * c 2) + α * c 2 := by
                rw [add_assoc, hchar2, add_zero]
            _ = c 2 * α := by rw [h2, zero_add, mul_comm]
        have hc0 : c 0 = c 2 * α ^ 2 := by
          have hid :
              c 0 + c 2 * α ^ 2 + (α ^ 2 * c 1 + α ^ 2 * c 1) +
                  (c 2 * α ^ 3 + c 2 * α ^ 3) + (c 2 + c 2) =
                (c 0 + α ^ 2 * c 1 + c 2) + (α ^ 2 * c 1 + c 2 * α ^ 3) +
                  c 2 * (α ^ 3 + α ^ 2 + 1) := by
            ring
          simp only [hchar2, add_zero, h1, hcase0, mul_zero, zero_add] at hid
          have hsum : c 0 + c 2 * α ^ 2 = 0 := by
            calc c 0 + c 2 * α ^ 2 = α ^ 2 * (c 2 * α) + c 2 * α ^ 3 := by
                  simpa [hc1] using hid
              _ = c 2 * α ^ 3 + c 2 * α ^ 3 := by ring
              _ = 0 := hchar2 _
          calc c 0 = (c 0 + c 2 * α ^ 2) + c 2 * α ^ 2 := by rw [add_assoc, hchar2, add_zero]
            _ = c 2 * α ^ 2 := by rw [hsum, zero_add]
        ext i
        fin_cases i <;> simp [hc0, hc1, smul_eq_mul]
  obtain ⟨h, w₀, hh_li, hw₀_K, hw₀_span, hw₀_orth, hchar_raw⟩ := hexists_hw
  obtain ⟨g, hg_li, hdual_eq, _⟩ :=
    exists_gabidulin_parityCheckMat F hh_li (by omega : 1 ≤ 1) (by omega : 1 < 3)
  have hdual_dual :
      (gabidulinCode F g 2).IsParityCheckMatrix (gabidulinGenMat F h (3 - 2)) := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual]
    have hsymm := Submodule.euclideanDual_euclideanDual (gabidulinCode F h 1)
    have hH_eq : (gabidulinCode F h 1).euclideanDual = gabidulinCode F g 2 := by
      simpa using hdual_eq
    rw [← hH_eq, hsymm]
    exact isGeneratorMatrix_gabidulinGenMat F h 1
  let V : Fin 3 → Submodule F L := fun _ ↦ Submodule.span F (Set.range β)
  have hw₀_wt : RankMetric.rankWeight F L w₀ = 3 := by
    rw [RankMetric.rankWeight_def, RankMetric.colSupport_def, hw₀_span,
      finrank_span_eq_card hβ_li, Fintype.card_fin]
  have hw₀_mem : w₀ ∈ rgssCode (gabidulinCode F g 2) V := by
    rw [mem_rgssCode_iff]
    refine ⟨?_, fun i ↦ by dsimp only [V]; rw [← hK_eq_span]; exact hw₀_K i⟩
    rw [LinearCode.isParityCheckMatrix_iff_mem.mp hdual_dual]
    ext r
    fin_cases r
    simpa [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Fin.sum_univ_three] using
      hw₀_orth
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hwt0 : RankMetric.rankWeight F L w₀ = 0 := by rw [h0, RankMetric.rankWeight_zero]
    omega
  have hne : rgssCode (gabidulinCode F g 2) V ≠ ⊥ := by
    intro hbot
    rw [hbot] at hw₀_mem
    exact hw₀_ne ((Submodule.mem_bot F).mp hw₀_mem)
  have hchar : ∀ c ∈ rgssCode (gabidulinCode F g 2) V, c = c 2 • w₀ := by
    intro c hc
    obtain ⟨hcC, hcV⟩ := mem_rgssCode_iff.mp hc
    have hcK : ∀ i : Fin 3, c i ∈ K := fun i ↦ by
      have hi := hcV i
      dsimp only [V] at hi
      rwa [← hK_eq_span] at hi
    have horth := congr_fun (LinearCode.isParityCheckMatrix_iff_mem.mp hdual_dual c |>.mp hcC) 0
    have horth' : h 0 * c 0 + h 1 * c 1 + h 2 * c 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Fin.sum_univ_three] using
        horth
    exact hchar_raw c hcK horth'
  have hrgss_dist :
      setRankMinDist F L (rgssCode (gabidulinCode F g 2) V : Set (Fin 3 → L)) = 3 := by
    apply le_antisymm
    · exact setRankMinDist_le_card F L _
    · rw [le_setRankMinDist_iff_rankWeight_submodule F L hne]
      intro c hc hc0
      have hc_eq := hchar c hc
      have hc2_ne : c 2 ≠ 0 := fun h20 ↦ hc0 (by rw [hc_eq, h20, zero_smul])
      rw [hc_eq, RankMetric.rankWeight_smul_of_ne_zero F L hc2_ne, hw₀_wt]
  have hparent_dist :
      RankMetric.rankMinDist F L (parentGabidulinCode F β 2) = 2 :=
    rankMinDist_parentGabidulinCode F hβ_li (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)
  refine ⟨g, β, V, hg_li, hβ_li, fun _ ↦ rfl, hne, ?_⟩
  rw [hparent_dist, hrgss_dist]
  omega

/-- **Counterexample to the reversed minimum-distance inequality in Section 5 (line 671)**:
over $F = \mathbb{F}_2$ and $L = \mathbb{F}_{64}$ ($m = 6$), taking $n = 3$, $k = 2$, $d = 2$ and
$V_0 = V_1 = V_2 = K \cong \mathbb{F}_8$ ($s = 3$), there exists a $[3, 2, 2]$-Gabidulin code
$\mathrm{Gab}_2(\mathbf{g})$ whose RGSS code is nonzero and has minimum rank distance `3`, strictly
larger than the parent code's minimum rank distance `2`. -/
theorem exists_rankMinDist_parentCode_lt_rgssCode :
    ∃ (g : Fin 3 → GaloisField 2 6) (β : Fin 3 → GaloisField 2 6)
      (V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 6)),
      LinearIndependent (ZMod 2) g ∧
      LinearIndependent (ZMod 2) β ∧
      (∀ i, V i = Submodule.span (ZMod 2) (Set.range β)) ∧
      rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥ ∧
      RankMetric.rankMinDist (ZMod 2) (GaloisField 2 6) (parentGabidulinCode (ZMod 2) β 2) <
        setRankMinDist (ZMod 2) (GaloisField 2 6)
          (rgssCode (gabidulinCode (ZMod 2) g 2) V : Set (Fin 3 → GaloisField 2 6)) :=
  exists_rankMinDist_parentCode_lt_rgssCode_of_finrank (GaloisField 2 6)
    (@GaloisField.finrank 2 ⟨Nat.prime_two⟩ 6 (by norm_num : (6 : ℕ) ≠ 0))

/-! ### 3. Counterexample to Literal Block-Power Matrix in Section 4.2 Proposition -/

/-- **Counterexample to the literal block-power matrix in Section 4.2 Proposition (lines
621–623)**: over $F = \mathbb{F}_2$ and $L = \mathbb{F}_8$ ($m = 3$), there exist a basis `B`,
coordinate bases `B_j : Fin 3 → Module.Basis (Fin 3) F L`, and an $F$-linearly independent
evaluation vector `g : Fin 3 → L` such that the literal block-power matrix
`G_pow (i, r) (j, c) = ((expGenMatBlock B (B_j j) (g j)) ^ (Nat.card F ^ i.val)) r c`
is *not* a generator matrix of `expandedCode (gabidulinCode F g 2) B_j`. -/
theorem exists_not_isGeneratorMatrix_blockPow_gabidulin :
    ∃ (B : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (B_j : Fin 3 → Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (g : Fin 3 → GaloisField 2 3),
      LinearIndependent (ZMod 2) g ∧
      ¬ (expandedCode (gabidulinCode (ZMod 2) g 2) B_j).IsGeneratorMatrix
        (Matrix.of fun (ir : Fin 2 × Fin 3) (jc : Fin 3 × Fin 3) ↦
          ((expGenMatBlock B (B_j jc.1) (g jc.1)) ^ (Nat.card (ZMod 2) ^ ir.1.val)) ir.2 jc.2) := by
  classical
  let F := ZMod 2
  let L := GaloisField 2 3
  have hm : Module.finrank F L = 3 :=
    @GaloisField.finrank 2 ⟨Nat.prime_two⟩ 3 (by norm_num : (3 : ℕ) ≠ 0)
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  have : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = 8 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := L), hm,
      Nat.card_zmod]
    norm_num
  have hchar2 : ∀ x : L, x + x = 0 := fun x ↦ by
    have h2 : (2 : F) = 0 := rfl
    calc x + x = (2 : F) • x := (two_smul F x).symm
      _ = 0 := by rw [h2, zero_smul]
  have hnot_top : Submodule.span F ({(1 : L)} : Set L) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfin := congrArg (fun S : Submodule F L ↦ Module.finrank F S) htop
    rw [finrank_top, hm, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)] at hfin
    omega
  obtain ⟨α, _, hα_not⟩ := IsConcreteLE.exists_of_lt hnot_top
  have hα0 : α ≠ 0 := fun h0 ↦ hα_not (h0 ▸ Submodule.zero_mem _)
  have hα1 : α ≠ 1 := fun h1 ↦ hα_not (h1 ▸ Submodule.subset_span (Set.mem_singleton _))
  have hα7 : α ^ 7 = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one α hα0
    simpa [hcardL] using hpow
  let v : Fin 3 → L := ![1, α, α ^ 2]
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : a 0 • (1 : L) + a 1 • α + a 2 • α ^ 2 = 0 := by
      simpa [v, Fin.sum_univ_three] using ha
    have ha2 : a 2 = 0 := by
      by_contra ha2_nz
      have ha2_eq1 : a 2 = 1 := by
        generalize a 2 = x at ha2_nz ⊢
        fin_cases x
        · exact absurd rfl ha2_nz
        · rfl
      rw [ha2_eq1, one_smul] at ha'
      have hcase : (a 0 = 0 ∧ a 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0) ∨
          (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 1 ∧ a 1 = 1) := by
        have hz : ∀ x y : ZMod 2, (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨
            (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) := by decide
        exact hz (a 0) (a 1)
      rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at ha'
        exact pow_ne_zero 2 hα0 ha'
      · rw [h0, h1, one_smul, zero_smul, add_zero] at ha'
        have hsq : (α + 1) ^ 2 = 0 := by
          calc (α + 1) ^ 2 = 1 + α ^ 2 + (α + α) := by ring
            _ = 0 := by rw [ha', hchar2, add_zero]
        have h10 : α + 1 = 0 := eq_zero_of_pow_eq_zero hsq
        exact hα1 (by
          calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
            _ = 1 := by rw [h10, zero_add])
      · rw [h0, h1, zero_smul, one_smul, zero_add] at ha'
        have hfac : α * (α + 1) = 0 := by linear_combination ha'
        rcases mul_eq_zero.mp hfac with h0' | h10
        · exact hα0 h0'
        · exact hα1 (by
            calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
              _ = 1 := by rw [h10, zero_add])
      · rw [h0, h1, one_smul, one_smul] at ha'
        have hα3 : α ^ 3 = 1 := by
          have h13 : α ^ 3 + 1 = 0 := by
            calc α ^ 3 + 1 = (α + 1) * (1 + α + α ^ 2) - (α ^ 2 + α ^ 2) - (α + α) := by ring
              _ = 0 := by rw [ha', mul_zero, hchar2, hchar2, sub_zero, sub_zero]
          calc α ^ 3 = (α ^ 3 + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
            _ = 1 := by rw [h13, zero_add]
        exact hα1 (by
          calc α = α * (α ^ 3) ^ 2 := by rw [hα3, one_pow, mul_one]
            _ = α ^ 7 := by ring
            _ = 1 := hα7)
    rw [ha2, zero_smul, add_zero] at ha'
    have ha1 : a 1 = 0 := by
      by_contra ha1_nz
      have ha1_eq1 : a 1 = 1 := by
        generalize a 1 = x at ha1_nz ⊢
        fin_cases x
        · exact absurd rfl ha1_nz
        · rfl
      rw [ha1_eq1, one_smul] at ha'
      by_cases ha0 : a 0 = 0
      · rw [ha0, zero_smul, zero_add] at ha'; exact hα0 ha'
      · have ha0_eq1 : a 0 = 1 := by
          generalize a 0 = x₀ at ha0 ⊢
          dsimp only [F] at x₀ ha0 ⊢
          fin_cases x₀
          · exact absurd rfl ha0
          · rfl
        rw [ha0_eq1, one_smul] at ha'
        exact hα1 (by
          calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, hchar2, add_zero]
            _ = 1 := by rw [ha', zero_add])
    rw [ha1, zero_smul, add_zero] at ha'
    have ha0 : a 0 = 0 := by
      by_contra ha0_nz
      have ha0_eq1 : a 0 = 1 := by
        generalize a 0 = x₀ at ha0_nz ⊢
        dsimp only [F] at x₀ ha0_nz ⊢
        fin_cases x₀
        · exact absurd rfl ha0_nz
        · rfl
      rw [ha0_eq1, one_smul] at ha'
      exact one_ne_zero ha'
    intro r; fin_cases r <;> assumption
  let B : Module.Basis (Fin 3) F L :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hm])
  have hB_apply : ∀ r : Fin 3, B r = v r := fun r ↦ by simp [B]
  let B₁ : Module.Basis (Fin 3) F L := B.reindex (Equiv.swap (0 : Fin 3) (1 : Fin 3))
  let B_j : Fin 3 → Module.Basis (Fin 3) F L := ![B, B₁, B]
  let g : Fin 3 → L := v
  refine ⟨B, B_j, g, hv_li, ?_⟩
  intro hgen
  let Gpow : Matrix (Fin 2 × Fin 3) (Fin 3 × Fin 3) F :=
    Matrix.of fun (ir : Fin 2 × Fin 3) (jc : Fin 3 × Fin 3) ↦
      ((expGenMatBlock B (B_j jc.1) (g jc.1)) ^ (Nat.card F ^ ir.1.val)) ir.2 jc.2
  have hrow_mem : Gpow.row (1, 0) ∈ expandedCode (gabidulinCode F g 2) B_j := by
    rw [LinearCode.isGeneratorMatrix_def] at hgen
    rw [← hgen, Matrix.mem_generatedBy_iff]
    refine ⟨Pi.single ((1 : Fin 2), (0 : Fin 3)) (1 : F), ?_⟩
    ext jc
    simp [Matrix.vecMul, dotProduct, Pi.single_apply, Gpow, F]
  let c : Fin 3 → L := (expBases B_j).symm (Gpow.row (1, 0))
  have hc_gab : c ∈ gabidulinCode F g 2 := mem_expandedCode_iff.mp hrow_mem
  have hc_eval : ∀ j : Fin 3, c j = ∑ t : Fin 3, Gpow (1, 0) (j, t) • B_j j t := fun j ↦
    expBases_symm_apply B_j (Gpow.row (1, 0)) j
  have hM0 : expGenMatBlock B B (1 : L) = (1 : Matrix (Fin 3) (Fin 3) F) := by
    ext r t
    simp [expGenMatBlock_apply, Matrix.one_apply, Finsupp.single_apply]
  have hM1_row0 : ∀ t : Fin 3, expGenMatBlock B B₁ α 0 t = if t = 0 then 1 else 0 := fun t ↦ by
    rw [expGenMatBlock_apply, hB_apply 0]
    have hB10 : B₁ 0 = α := by
      simp [B₁, Module.Basis.reindex_apply, hB_apply, v]
    have h1α : v 0 * α = B₁ 0 := by simp [v, hB10]
    rw [h1α, B₁.repr_self, Finsupp.single_apply]
    by_cases ht : t = 0 <;> simp [ht, eq_comm]
  have hc0 : c 0 = 1 := by
    rw [hc_eval 0]
    have hG0 : ∀ t : Fin 3, Gpow (1, 0) (0, t) = if t = 0 then 1 else 0 := fun t ↦ by
      simp only [Gpow, Matrix.of_apply, Fin.val_one, pow_one, B_j,
        Matrix.cons_val_zero, g, v, hM0, one_pow, Matrix.one_apply]
      by_cases ht : t = 0 <;> simp [ht, eq_comm]
    simp [hG0, B_j, hB_apply, v]
  have hc1 : c 1 = α := by
    rw [hc_eval 1]
    have hG1 : ∀ t : Fin 3, Gpow (1, 0) (1, t) = if t = 0 then 1 else 0 := fun t ↦ by
      change ((expGenMatBlock B B₁ α) ^ (Nat.card F ^ (1 : Fin 2).val)) 0 t = _
      have hexp : Nat.card F ^ (1 : Fin 2).val = 2 := by simp [F]
      rw [hexp, sq, Matrix.mul_apply]
      simp_rw [hM1_row0]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hM1_row0 t
    simp [hG1, B_j, B₁, Module.Basis.reindex_apply, hB_apply, v]
  have hc2 : c 2 = α ^ 4 := by
    rw [hc_eval 2]
    have hM2_sq : (expGenMatBlock B B (α ^ 2)) ^ 2 = expGenMatBlock B B (α ^ 4) := by
      rw [sq, ← expGenMatBlock_mul_self]
      congr 1; ring
    have hG2 : ∀ t : Fin 3, Gpow (1, 0) (2, t) = B.repr (α ^ 4) t := fun t ↦ by
      change ((expGenMatBlock B B (α ^ 2)) ^ (Nat.card F ^ (1 : Fin 2).val)) 0 t = _
      have hexp : Nat.card F ^ (1 : Fin 2).val = 2 := by simp [F]
      rw [hexp, hM2_sq, expGenMatBlock_apply, hB_apply 0]
      simp [v]
    simp_rw [hG2]
    exact B.sum_repr (α ^ 4)
  have hgen_gab := isGeneratorMatrix_gabidulinGenMat F g 2
  rw [LinearCode.isGeneratorMatrix_def] at hgen_gab
  rw [← hgen_gab, Matrix.mem_generatedBy_iff] at hc_gab
  obtain ⟨u, hu⟩ := hc_gab
  have hu_at : ∀ j : Fin 3, u 0 * g j + u 1 * (g j) ^ 2 = c j := fun j ↦ by
    have hj := congr_fun hu j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, gabidulinGenMat_apply_eq_frobPow,
      Fin.val_zero, Fin.val_one, frobPow_eq_pow, pow_zero, pow_one, F, Nat.card_zmod] at hj
    exact hj
  have heq0 : u 0 + u 1 = 1 := by
    simpa [g, v, hc0] using hu_at 0
  have heq1 : u 0 * α + u 1 * α ^ 2 = α := by
    simpa [g, v, hc1] using hu_at 1
  have heq2 : u 0 * α ^ 2 + u 1 * α ^ 4 = α ^ 4 := by
    have h := hu_at 2
    rw [hc2] at h
    change u 0 * α ^ 2 + u 1 * (α ^ 2) ^ 2 = α ^ 4 at h
    have hp4 : (α ^ 2) ^ 2 = α ^ 4 := by ring
    rwa [hp4] at h
  have hu1_eq0 : u 1 = 0 := by
    have hmul : u 1 * α * (α + 1) = 0 := by
      calc u 1 * α * (α + 1)
          = (u 0 * α + u 1 * α ^ 2 + α) + (u 0 + u 1 + 1) * α -
              (u 0 * α + u 0 * α) - (α + α) := by ring
        _ = (α + α) + (1 + 1) * α - 0 - 0 := by
            rw [heq1, heq0, hchar2 (u 0 * α), hchar2 α]
        _ = 0 := by rw [hchar2, hchar2, zero_mul, add_zero, sub_zero, sub_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · rcases mul_eq_zero.mp h1 with hu1 | hα0'
      · exact hu1
      · exact absurd hα0' hα0
    · exact absurd (by
        calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
          _ = 1 := by rw [h2, zero_add]) hα1
  have hu0_eq1 : u 0 = 1 := by simpa [hu1_eq0] using heq0
  rw [hu0_eq1, hu1_eq0, one_mul, zero_mul, add_zero] at heq2
  have hsq : α ^ 2 * (α + 1) ^ 2 = 0 := by
    calc α ^ 2 * (α + 1) ^ 2 = (α ^ 4 + α ^ 2) + α ^ 2 * (α + α) := by ring
      _ = (α ^ 2 + α ^ 2) + α ^ 2 * 0 := by rw [← heq2, hchar2 α]
      _ = 0 := by rw [hchar2, mul_zero, add_zero]
  rcases mul_eq_zero.mp hsq with h0' | h1'
  · exact pow_ne_zero 2 hα0 h0'
  · have h10 : α + 1 = 0 := eq_zero_of_pow_eq_zero h1'
    exact hα1 (by
      calc α = (α + 1) + 1 := by rw [add_assoc, hchar2, add_zero]
        _ = 1 := by rw [h10, zero_add])

end Counterexamples

end Papers.arxiv_2301_12523
