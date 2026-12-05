module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03045.Contours

/-!
# Contour Energy Representation, Peierls Exponential Bound, and Errata Witnesses

Formalization of Lemmas 4, 5, and 6 from Section 5 of Rahmatullaev, Rasulova, and Asqarov
(`arXiv:2303.03045v1`, lines 585–626), together with the repaired formulations and explicit
genuine-carrier counterexamples to the unguarded source statements.

## Main declarations

* `Papers.arxiv_2303_03045.finiteVolPlusHam`, `Papers.arxiv_2303_03045.boundaryPlusZeroBalls`,
  `Papers.arxiv_2303_03045.finiteVolPlusHam_eq_contour_rep` (Repaired Lemma 4).
* `Papers.arxiv_2303_03045.interiorMinusZeroBalls`,
  `Papers.arxiv_2303_03045.card_boundaryPlusBalls_eq_add_imp`,
  `Papers.arxiv_2303_03045.card_boundaryMinusBalls_eq_add_imp_of_pos`,
  `Papers.arxiv_2303_03045.card_boundaryMinusBalls_zero_eq_add_imp_add_interior`,
  `Papers.arxiv_2303_03045.card_boundaryMinusBalls_zero_ge` (Repaired Lemma 6).
* `Papers.arxiv_2303_03045.finiteVolPlusHam_sub_contourErase_ge`,
  `Papers.arxiv_2303_03045.plusVolPartition`, `Papers.arxiv_2303_03045.contourProb`,
  `Papers.arxiv_2303_03045.lemma5_peierls_contourProb_le` (Lemma 5).
* `Papers.arxiv_2303_03045.erratum_rawEdgeNeighborhood_singleton`,
  `Papers.arxiv_2303_03045.erratum_nested_contour_collapse`,
  `Papers.arxiv_2303_03045.erratum_lemma4_counterexample`,
  `Papers.arxiv_2303_03045.erratum_lemma6_outside_omega_counterexample`,
  `Papers.arxiv_2303_03045.erratum_lemma6_in_omega_counterexample`.

## Source correspondence

Corresponds to Section 5 (Lemmas 4, 5, 6 and Eqs. (20)–(24)) of `arXiv:2303.03045v1`:
* Lemma 4 (Eq. 20, repaired to $|M_n| U_{+,0}$): `finiteVolPlusHam_eq_contour_rep`.
* Lemma 6 (repaired for $\sigma_n \in \Omega_\gamma$, equality for $\partial_i^+$ and
  $\partial_i^-$ with $i \ge 1$, inequality for $\partial_0^-$):
  `card_boundaryPlusBalls_eq_add_imp`, `card_boundaryMinusBalls_eq_add_imp_of_pos`,
  `card_boundaryMinusBalls_zero_ge`.
* Lemma 5 (Eqs. (22)–(24)): `contourProb`, `lemma5_peierls_contourProb_le`.

## Formalization Notes

* Line 553 (`erratum_rawEdgeNeighborhood_singleton`): $D_{\mathrm{edge}}(\{x\}) = \emptyset$
  for distinct isolated singletons on $\Gamma^2$.
* Lines 571–576 (`erratum_nested_contour_collapse`): properties (i)–(ii) without disjoint
  interiors permit nested contours $\{1\}$ and $V_4$ collapsing under $\tau \mapsto \sigma_\tau$.
* Lines 587–590 (`erratum_lemma4_counterexample`): Eq. (20) uses $|M_{n+2}| U_{+,0}$ instead of
  $|M_n| U_{+,0}$, failing on $\Gamma^2$ at $(J_1, J_2, \alpha) = (-2, -1, -1) \in
  \mathrm{int}\, A_{+,0}$ and $n = 0$.
* Lines 608–610 (`erratum_lemma6_outside_omega_counterexample`,
  `erratum_lemma6_in_omega_counterexample`): Lemma 6 quantifies over all $\sigma_n \in
  \Omega_{V_n}$ rather than $\Omega_\gamma$, and even inside $\Omega_\gamma$ equality fails at
  $i = 0$ for $\partial_0^-$ when $\mathrm{Int}\,\gamma = V_2$.
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section RepairedLemma4

/-- Finite-volume conditional Hamiltonian $H_n(\sigma_n) \equiv H_{V_n}(\sigma_n \mid
\omega_{V'_n} = +1)$ (`main.tex` line 587). -/
noncomputable def finiteVolPlusHam (k n : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) : ℝ :=
  condHam k J₁ J₂ α (cayleyBall k n) σ (fun _ ↦ true)

/-- Definitional unfolding of `finiteVolPlusHam`. -/
theorem finiteVolPlusHam_def (k n : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) :
    finiteVolPlusHam k n J₁ J₂ α σ =
      condHam k J₁ J₂ α (cayleyBall k n) σ (fun _ ↦ true) := rfl

/-- Boundary subset $\partial_0^+(\sigma_n)$ of balls in $M_n$ having center spin $+1$ and $0$
flipped neighbors. -/
noncomputable def boundaryPlusZeroBalls (k n : ℕ) (σ : CayleyGroup k → Bool) :
    Finset (unitBallSet k) := by
  classical
  exact (ballDomain k (cayleyBall k n)).filter fun b ↦
    σ (unitBallCenter b) = true ∧ flippedNeighborCount k σ (unitBallCenter b) = 0

@[simp, grind =] theorem mem_boundaryPlusZeroBalls_iff {k n : ℕ} {σ : CayleyGroup k → Bool}
    {b : unitBallSet k} :
    b ∈ boundaryPlusZeroBalls k n σ ↔
      b ∈ ballDomain k (cayleyBall k n) ∧
        σ (unitBallCenter b) = true ∧ flippedNeighborCount k σ (unitBallCenter b) = 0 := by
  classical simp [boundaryPlusZeroBalls]

private lemma ballDomain_split_sum {k n : ℕ} {σ : CayleyGroup k → Bool}
    (hplus : ∀ x ∉ cayleyBall k n, σ x = true) (f : unitBallSet k → ℝ) :
    ∑ b ∈ ballDomain k (cayleyBall k n), f b =
      ∑ i ∈ Finset.Icc 1 (k + 1), ∑ b ∈ boundaryPlusBalls k n σ i, f b +
        ∑ i ∈ Finset.Icc 0 (k + 1), ∑ b ∈ boundaryMinusBalls k n σ i, f b +
        ∑ b ∈ boundaryPlusZeroBalls k n σ, f b := by
  classical
  let P1 := (Finset.Icc 1 (k + 1)).biUnion (boundaryPlusBalls k n σ)
  let M1 := (Finset.Icc 0 (k + 1)).biUnion (boundaryMinusBalls k n σ)
  let Z0 := boundaryPlusZeroBalls k n σ
  have hP_sub : P1 ⊆ ballDomain k (cayleyBall k n) := by
    intro b hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    exact boundaryPlusBalls_subset_ballDomain (Finset.mem_Icc.mp hi).1 hplus hbi
  have hM_sub : M1 ⊆ ballDomain k (cayleyBall k n) := by
    intro b hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨i, _, hbi⟩ := hb
    exact boundaryMinusBalls_subset_ballDomain hplus hbi
  have hZ_sub : Z0 ⊆ ballDomain k (cayleyBall k n) := fun b hb ↦
    (mem_boundaryPlusZeroBalls_iff.mp hb).1
  have hU_eq : P1 ∪ M1 ∪ Z0 = ballDomain k (cayleyBall k n) := by
    ext b
    rw [Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ((hb | hb) | hb)
      · exact hP_sub hb
      · exact hM_sub hb
      · exact hZ_sub hb
    · intro hb
      have hdom : b ∈ ballDomain k (cayleyBall k (n + 2)) :=
        ballDomain_mono (cayleyBall_mono (by omega)) hb
      have hcnt : flippedNeighborCount k σ (unitBallCenter b) ≤ k + 1 :=
        flippedNeighborCount_le k σ _
      cases hspin : σ (unitBallCenter b)
      · left; right
        rw [Finset.mem_biUnion]
        exact ⟨flippedNeighborCount k σ (unitBallCenter b),
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt⟩,
          mem_boundaryMinusBalls_iff.mpr ⟨hdom, hspin, rfl⟩⟩
      · by_cases hc0 : flippedNeighborCount k σ (unitBallCenter b) = 0
        · right
          exact mem_boundaryPlusZeroBalls_iff.mpr ⟨hb, hspin, hc0⟩
        · left; left
          rw [Finset.mem_biUnion]
          exact ⟨flippedNeighborCount k σ (unitBallCenter b),
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hc0, hcnt⟩,
            mem_boundaryPlusBalls_iff.mpr ⟨hdom, hspin, rfl⟩⟩
  have hdisj_P : (Finset.Icc 1 (k + 1) : Set ℕ).PairwiseDisjoint (boundaryPlusBalls k n σ) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_boundaryPlusBalls_iff] at hb1 hb2
    exact hij (hb1.2.2.symm.trans hb2.2.2)
  have hdisj_M : (Finset.Icc 0 (k + 1) : Set ℕ).PairwiseDisjoint (boundaryMinusBalls k n σ) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_boundaryMinusBalls_iff] at hb1 hb2
    exact hij (hb1.2.2.symm.trans hb2.2.2)
  have hdisj_PM : Disjoint P1 M1 := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [Finset.mem_biUnion] at hb1 hb2
    obtain ⟨_, _, h1⟩ := hb1
    obtain ⟨_, _, h2⟩ := hb2
    rw [mem_boundaryPlusBalls_iff] at h1
    rw [mem_boundaryMinusBalls_iff] at h2
    simp [h1.2.1] at h2
  have hdisj_PMZ : Disjoint (P1 ∪ M1) Z0 := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_boundaryPlusZeroBalls_iff] at hb2
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hb1
    rcases hb1 with ⟨i, hi, hb⟩ | ⟨i, _, hb⟩
    · rw [mem_boundaryPlusBalls_iff] at hb
      have := (Finset.mem_Icc.mp hi).1
      omega
    · rw [mem_boundaryMinusBalls_iff] at hb
      simp [hb2.2.1] at hb
  rw [← hU_eq, Finset.sum_union hdisj_PMZ, Finset.sum_union hdisj_PM,
    Finset.sum_biUnion hdisj_P, Finset.sum_biUnion hdisj_M]

/-- **Repaired Lemma 4** (`arXiv:2303.03045`, Sec. 5, Eq. 20): for any configuration $\sigma$
agreeing with $+1$ outside $V_n$, the conditional Hamiltonian $H_n(\sigma)$ expands over $M_n$
with baseline $|M_n| \cdot U_{+,0}$. -/
theorem finiteVolPlusHam_eq_contour_rep {k n : ℕ} (J₁ J₂ α : ℝ)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true) :
    finiteVolPlusHam k n J₁ J₂ α σ =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (energyLevel k J₁ J₂ α true i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryPlusBalls k n σ i).card : ℝ) +
      ∑ i ∈ Finset.Icc 0 (k + 1),
        (energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryMinusBalls k n σ i).card : ℝ) +
      ((ballDomain k (cayleyBall k n)).card : ℝ) * energyLevel k J₁ J₂ α true 0 := by
  have hsplice : spliceConfig (cayleyBall k n) σ (fun _ ↦ true) = σ :=
    spliceConfig_eq_left_of_eq_outside hplus
  have hham : finiteVolPlusHam k n J₁ J₂ α σ =
      ∑ b ∈ ballDomain k (cayleyBall k n),
        constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) := by
    rw [finiteVolPlusHam_def, condHam_def, hsplice]
  rw [hham]
  let u0 := energyLevel k J₁ J₂ α true 0
  have hsplit := ballDomain_split_sum hplus
    (fun b ↦ constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b))
  have hsplit_one := ballDomain_split_sum (k := k) (n := n) (σ := σ) hplus (fun _ ↦ (1 : ℝ))
  have hP : ∀ i ∈ Finset.Icc 1 (k + 1),
      ∑ b ∈ boundaryPlusBalls k n σ i, constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) =
        energyLevel k J₁ J₂ α true i * ((boundaryPlusBalls k n σ i).card : ℝ) := by
    intro i _
    have hcon : ∀ b ∈ boundaryPlusBalls k n σ i,
        constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) = energyLevel k J₁ J₂ α true i := by
      intro b hb
      obtain ⟨_, hc, hcnt⟩ := mem_boundaryPlusBalls_iff.mp hb
      rw [constFieldBallEnergy_eq_energyLevel, hc, hcnt]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hM : ∀ i ∈ Finset.Icc 0 (k + 1),
      ∑ b ∈ boundaryMinusBalls k n σ i, constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) =
        energyLevel k J₁ J₂ α false i * ((boundaryMinusBalls k n σ i).card : ℝ) := by
    intro i _
    have hcon : ∀ b ∈ boundaryMinusBalls k n σ i,
        constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) = energyLevel k J₁ J₂ α false i := by
      intro b hb
      obtain ⟨_, hc, hcnt⟩ := mem_boundaryMinusBalls_iff.mp hb
      rw [constFieldBallEnergy_eq_energyLevel, hc, hcnt]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hZ : ∑ b ∈ boundaryPlusZeroBalls k n σ,
      constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) =
        u0 * ((boundaryPlusZeroBalls k n σ).card : ℝ) := by
    have hcon : ∀ b ∈ boundaryPlusZeroBalls k n σ,
        constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) = u0 := by
      intro b hb
      obtain ⟨_, hc, hcnt⟩ := mem_boundaryPlusZeroBalls_iff.mp hb
      rw [constFieldBallEnergy_eq_energyLevel, hc, hcnt]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsplit, Finset.sum_congr rfl hP, Finset.sum_congr rfl hM, hZ]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit_one
  have hZcard : ((boundaryPlusZeroBalls k n σ).card : ℝ) =
      ((ballDomain k (cayleyBall k n)).card : ℝ) -
        ∑ i ∈ Finset.Icc 1 (k + 1), ((boundaryPlusBalls k n σ i).card : ℝ) -
        ∑ i ∈ Finset.Icc 0 (k + 1), ((boundaryMinusBalls k n σ i).card : ℝ) := by
    linarith
  rw [hZcard]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end RepairedLemma4

section RepairedLemma6AndLemma5

private lemma notMem_contourInt_other_of_mem_ball {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool}
    {γ γ' : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    (hγ' : γ' ∈ configContours k n σ) (hne : γ ≠ γ') {b : unitBallSet k}
    {u : CayleyGroup k} (hu_b : u ∈ b.1) (hu_int : u ∈ contourInt k hk γ) :
    ∀ x ∈ b.1, x ∉ contourInt k hk γ' := by
  intro x hx_b hx_int
  have hτ := configContours_isContourConfig (n := n) hk σ
  have h3 := dist_ge_three_of_disjoint_contourInt (hτ.1 γ hγ) (hτ.1 γ' hγ')
    (hτ.2.2.1 γ hγ γ' hγ' hne) (hτ.2.2.2 γ hγ γ' hγ' hne) u hu_int x hx_int
  have hu_d := mem_unitBall_iff.mp (by rw [unitBall_unitBallCenter b]; exact hu_b)
  have hx_d := mem_unitBall_iff.mp (by rw [unitBall_unitBallCenter b]; exact hx_b)
  have htri := (cayleyTree_connected k).dist_triangle (u := u) (v := unitBallCenter b) (w := x)
  rw [SimpleGraph.dist_comm (u := u) (v := unitBallCenter b)] at htri
  omega

private lemma erase_all_true_of_mem_ball_int {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    {b : unitBallSet k} {u : CayleyGroup k} (hu_b : u ∈ b.1) (hu_int : u ∈ contourInt k hk γ) :
    ∀ x ∈ b.1, contourErase k hk γ σ x = true := by
  intro x hx_b
  by_cases hxγ : x ∈ contourInt k hk γ
  · exact contourErase_of_mem σ hxγ
  · rw [contourErase_of_notMem σ hxγ]
    by_contra hne
    have hf : σ x = false := by cases h : σ x <;> simp_all
    rw [← contourToSpinConfig_configContours hk hplus] at hf
    rw [contourToSpinConfig_eq_false_iff] at hf
    obtain ⟨γ', hγ', hxγ'⟩ := hf
    have hne_γγ' : γ ≠ γ' := fun heq ↦ hxγ (heq ▸ hxγ')
    exact notMem_contourInt_other_of_mem_ball hk hγ hγ' hne_γγ' hu_b hu_int x hx_b hxγ'

private lemma mem_ballDomain_supp_of_boundaryPlus {k n i : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    {b : unitBallSet k} (hb : b ∈ boundaryPlusBalls k n σ i)
    {u : CayleyGroup k} (hu_b : u ∈ b.1) (hu_int : u ∈ contourInt k hk γ) :
    b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
  obtain ⟨_, hc, _⟩ := mem_boundaryPlusBalls_iff.mp hb
  have hc_not : unitBallCenter b ∉ contourInt k hk γ := by
    intro hc_int
    have hmem : unitBallCenter b ∈ negBallVertices k n σ :=
      mem_negBallVertices_iff.mpr
        ⟨(configContours_isContourConfig (n := n) hk σ |>.1 γ hγ).contourInt_subset_cayleyBall
          ((configContours_isContourConfig (n := n) hk σ).2.1 γ hγ) hc_int,
          by
            rw [← contourToSpinConfig_configContours hk hplus, contourToSpinConfig_eq_false_iff]
            exact ⟨γ, hγ, hc_int⟩⟩
    have hf := (mem_negBallVertices_iff.mp hmem).2
    simp [hc] at hf
  have hc_b : unitBallCenter b ∈ b.1 := by
    rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
  obtain ⟨p, _, _⟩ := (cayleyTree_connected k).exists_path_of_dist u (unitBallCenter b)
  obtain ⟨e, hep, heb⟩ := exists_edge_in_walk_of_mem_notMem (contourInt k hk γ) p hu_int hc_not
  have he_supp : e ∈ contourSupp γ :=
    (configContours_isContourConfig (n := n) hk σ |>.1 γ hγ).contourInt_eq_biUnion.2 ▸ heb
  have hu_d : (cayleyTree k).dist (unitBallCenter b) u ≤ 1 :=
    mem_unitBall_iff.mp (by rw [unitBall_unitBallCenter b]; exact hu_b)
  rcases Nat.lt_or_eq_of_le hu_d with h0 | h1
  · have heq : unitBallCenter b = u := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
    exact absurd (heq ▸ hu_int) hc_not
  · have hadj : (cayleyTree k).Adj (unitBallCenter b) u := SimpleGraph.dist_eq_one_iff_adj.mp h1
    have hes : s(u, unitBallCenter b) ∈ contourSupp γ := by
      rw [← (configContours_isContourConfig (n := n) hk σ |>.1 γ hγ).contourInt_eq_biUnion.2]
      exact mem_edgeBoundary_mk_iff.mpr ⟨hadj.symm, Or.inl ⟨hu_int, hc_not⟩⟩
    exact mem_ballDomain_iff.mpr ⟨unitBallCenter b, Finset.mem_inter.mpr
      ⟨hc_b, mem_edgeFinsetVertices_iff.mpr
        ⟨s(u, unitBallCenter b), hes, Sym2.mem_mk_right u _⟩⟩⟩

private lemma mem_ballDomain_supp_of_boundaryMinus_pos {k n i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    {b : unitBallSet k} (hb : b ∈ boundaryMinusBalls k n σ i)
    {u : CayleyGroup k} (hu_b : u ∈ b.1) (hu_int : u ∈ contourInt k hk γ) :
    b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
  obtain ⟨_, hc, hcnt⟩ := mem_boundaryMinusBalls_iff.mp hb
  have hc_b : unitBallCenter b ∈ b.1 := by
    rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
  have hc_int : unitBallCenter b ∈ contourInt k hk γ := by
    by_contra hc_not
    have hf : σ (unitBallCenter b) = false := hc
    rw [← contourToSpinConfig_configContours hk hplus, contourToSpinConfig_eq_false_iff] at hf
    obtain ⟨γ', hγ', hcγ'⟩ := hf
    have hne : γ ≠ γ' := fun heq ↦ hc_not (heq ▸ hcγ')
    exact notMem_contourInt_other_of_mem_ball hk hγ hγ' hne hu_b hu_int
      (unitBallCenter b) hc_b hcγ'
  have hpos : ((directNeighbors k (unitBallCenter b)).filter
      fun x ↦ σ x ≠ σ (unitBallCenter b)).Nonempty :=
    Finset.card_pos.mp (by rw [← flippedNeighborCount_def, hcnt]; omega)
  obtain ⟨y, hy⟩ := hpos
  rw [Finset.mem_filter, mem_directNeighbors_iff] at hy
  have hy_true : σ y = true := by
    have := hy.2
    rw [hc] at this
    cases h : σ y <;> simp_all
  have hy_not : y ∉ contourInt k hk γ := by
    intro hy_int
    have hf : σ y = false := by
      rw [← contourToSpinConfig_configContours hk hplus, contourToSpinConfig_eq_false_iff]
      exact ⟨γ, hγ, hy_int⟩
    simp [hy_true] at hf
  have hes : s(unitBallCenter b, y) ∈ contourSupp γ := by
    rw [← (configContours_isContourConfig (n := n) hk σ |>.1 γ hγ).contourInt_eq_biUnion.2]
    exact mem_edgeBoundary_mk_iff.mpr ⟨hy.1, Or.inl ⟨hc_int, hy_not⟩⟩
  exact mem_ballDomain_iff.mpr ⟨unitBallCenter b, Finset.mem_inter.mpr
    ⟨hc_b, mem_edgeFinsetVertices_iff.mpr
      ⟨s(unitBallCenter b, y), hes, Sym2.mem_mk_left _ y⟩⟩⟩

private lemma boundary_disjoint_of_ballDomain_supp {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    {b : unitBallSet k} (hb : b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)))
    (himp : ∃ x ∈ b.1, σ x = false) :
    ∀ x ∈ b.1, contourErase k hk γ σ x = true := by
  obtain ⟨x, hx_b, hx_false⟩ := himp
  have heq := eq_contourSpinConfig_on_ballDomain_supp hk hplus hγ hb x hx_b
  rw [hx_false] at heq
  have hx_int : x ∈ contourInt k hk γ := contourSpinConfig_eq_false_iff.mp heq.symm
  exact erase_all_true_of_mem_ball_int hk hplus hγ hx_b hx_int

private lemma flippedNeighborCount_eq_of_eq_on_unitBall {k : ℕ}
    {σ₁ σ₂ : CayleyGroup k → Bool} {b : unitBallSet k}
    (h : ∀ x ∈ b.1, σ₁ x = σ₂ x) :
    flippedNeighborCount k σ₁ (unitBallCenter b) =
      flippedNeighborCount k σ₂ (unitBallCenter b) := by
  simp only [flippedNeighborCount_def]
  congr 1
  refine Finset.filter_congr fun x hx ↦ ?_
  have hcb : unitBallCenter b ∈ b.1 := by
    rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
  have hxb : x ∈ b.1 := by
    rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx
  rw [h x hxb, h _ hcb]

/-- **Repaired Lemma 6 (plus part)** (`arXiv:2303.03045`, Sec. 5): for $\sigma_n \in \Omega_\gamma$
and $i \ge 1$, $|\partial_i^+(\sigma_n)| = |\partial_i^+(\chi_\gamma(\sigma_n))| + |\gamma_i^+|$.
-/
theorem card_boundaryPlusBalls_eq_add_imp {k n i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    (boundaryPlusBalls k n σ i).card =
      (boundaryPlusBalls k n (contourErase k hk γ σ) i).card + (impPlusBalls k hk γ i).card := by
  classical
  let σ' := contourErase k hk γ σ
  have himp := impPlusBalls_eq_filter_boundaryPlusBalls hk hplus hγ (i := i)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := boundaryPlusBalls k n σ i)
    (p := fun b ↦ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)))
  rw [← himp] at hsplit
  have heq_other : (boundaryPlusBalls k n σ i).filter
      (fun b ↦ ¬ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ))) =
      boundaryPlusBalls k n σ' i := by
    ext b
    rw [Finset.mem_filter, mem_boundaryPlusBalls_iff, mem_boundaryPlusBalls_iff]
    constructor
    · rintro ⟨⟨hdom, hc, hcnt⟩, hnot⟩
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦
        hnot (mem_ballDomain_supp_of_boundaryPlus hk hplus hγ
          (mem_boundaryPlusBalls_iff.mpr ⟨hdom, hc, hcnt⟩) hx_b hx_int)
      have hσ_eq : ∀ x ∈ b.1, σ' x = σ x := fun x hx ↦ contourErase_of_notMem σ (hdisj x hx)
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      exact ⟨hdom, (hσ_eq _ hc_b).trans hc, hcnt_eq.trans hcnt⟩
    · rintro ⟨hdom, hc', hcnt'⟩
      have hex_false : ∃ x ∈ b.1, σ' x = false := by
        have hpos : ((directNeighbors k (unitBallCenter b)).filter
            fun x ↦ σ' x ≠ σ' (unitBallCenter b)).Nonempty :=
          Finset.card_pos.mp (by rw [← flippedNeighborCount_def, hcnt']; omega)
        obtain ⟨x, hx⟩ := hpos
        rw [Finset.mem_filter] at hx
        have hx_b : x ∈ b.1 := by
          rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx.1
        have hxf : σ' x = false := by
          have := hx.2
          rw [hc'] at this
          cases h : σ' x <;> simp_all
        exact ⟨x, hx_b, hxf⟩
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦ by
        obtain ⟨y, hy_b, hy_false⟩ := hex_false
        have hall := erase_all_true_of_mem_ball_int hk hplus hγ hx_b hx_int y hy_b
        change σ' y = true at hall
        simp [hy_false] at hall
      have hσ_eq : ∀ x ∈ b.1, σ x = σ' x := fun x hx ↦ (contourErase_of_notMem σ (hdisj x hx)).symm
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      have hnot : b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
        intro hb_supp
        obtain ⟨y, hy_b, hy_false⟩ := hex_false
        have hy_s : σ y = false := (hσ_eq y hy_b).trans hy_false
        have hall := boundary_disjoint_of_ballDomain_supp hk hplus hγ hb_supp ⟨y, hy_b, hy_s⟩ y hy_b
        change σ' y = true at hall
        simp [hy_false] at hall
      exact ⟨⟨hdom, (hσ_eq _ hc_b).trans hc', hcnt_eq.trans hcnt'⟩, hnot⟩
  rw [heq_other] at hsplit
  dsimp only [σ'] at hsplit
  omega

/-- **Repaired Lemma 6 (minus part, $i \ge 1$)** (`arXiv:2303.03045`, Sec. 5): for
$\sigma_n \in \Omega_\gamma$ and $i \ge 1$,
$|\partial_i^-(\sigma_n)| = |\partial_i^-(\chi_\gamma(\sigma_n))| + |\gamma_i^-|$. -/
theorem card_boundaryMinusBalls_eq_add_imp_of_pos {k n i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    (boundaryMinusBalls k n σ i).card =
      (boundaryMinusBalls k n (contourErase k hk γ σ) i).card + (impMinusBalls k hk γ i).card := by
  classical
  let σ' := contourErase k hk γ σ
  have himp := impMinusBalls_eq_filter_boundaryMinusBalls hk hplus hγ (i := i)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := boundaryMinusBalls k n σ i)
    (p := fun b ↦ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)))
  rw [← himp] at hsplit
  have heq_other : (boundaryMinusBalls k n σ i).filter
      (fun b ↦ ¬ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ))) =
      boundaryMinusBalls k n σ' i := by
    ext b
    rw [Finset.mem_filter, mem_boundaryMinusBalls_iff, mem_boundaryMinusBalls_iff]
    constructor
    · rintro ⟨⟨hdom, hc, hcnt⟩, hnot⟩
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦
        hnot (mem_ballDomain_supp_of_boundaryMinus_pos hk hi hplus hγ
          (mem_boundaryMinusBalls_iff.mpr ⟨hdom, hc, hcnt⟩) hx_b hx_int)
      have hσ_eq : ∀ x ∈ b.1, σ' x = σ x := fun x hx ↦ contourErase_of_notMem σ (hdisj x hx)
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      exact ⟨hdom, (hσ_eq _ hc_b).trans hc, hcnt_eq.trans hcnt⟩
    · rintro ⟨hdom, hc', _⟩
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦ by
        have hall := erase_all_true_of_mem_ball_int hk hplus hγ hx_b hx_int (unitBallCenter b) hc_b
        change σ' (unitBallCenter b) = true at hall
        simp [hc'] at hall
      have hσ_eq : ∀ x ∈ b.1, σ x = σ' x := fun x hx ↦ (contourErase_of_notMem σ (hdisj x hx)).symm
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      have hnot : b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
        intro hb_supp
        have hc_s : σ (unitBallCenter b) = false := (hσ_eq _ hc_b).trans hc'
        have hall := boundary_disjoint_of_ballDomain_supp hk hplus hγ hb_supp
          ⟨unitBallCenter b, hc_b, hc_s⟩ (unitBallCenter b) hc_b
        change σ' (unitBallCenter b) = true at hall
        simp [hc'] at hall
      exact ⟨⟨hdom, (hσ_eq _ hc_b).trans hc', hcnt_eq.trans ‹_›⟩, hnot⟩
  rw [heq_other] at hsplit
  dsimp only [σ'] at hsplit
  omega

/-- Interior $-$-balls $\partial_0^-(\sigma_n) \cap \mathrm{Int}\,\gamma$ not meeting
$V(\mathrm{supp}\,\gamma)$ (which are erased by $\chi_\gamma$ yet omitted from $\mathrm{imp}_0^-
\gamma$). -/
noncomputable def interiorMinusZeroBalls (k n : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (σ : CayleyGroup k → Bool) :
    Finset (unitBallSet k) := by
  classical
  exact (boundaryMinusBalls k n σ 0).filter fun b ↦
    b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) ∧ unitBallCenter b ∈ contourInt k hk γ

/-- Definitional unfolding of `interiorMinusZeroBalls`. -/
theorem interiorMinusZeroBalls_def (k n : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (σ : CayleyGroup k → Bool) :
    interiorMinusZeroBalls k n hk γ σ = by
      classical
      exact (boundaryMinusBalls k n σ 0).filter fun b ↦
        b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) ∧
          unitBallCenter b ∈ contourInt k hk γ := rfl

@[simp, grind =] theorem mem_interiorMinusZeroBalls_iff {k n : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {σ : CayleyGroup k → Bool}
    {b : unitBallSet k} :
    b ∈ interiorMinusZeroBalls k n hk γ σ ↔
      b ∈ boundaryMinusBalls k n σ 0 ∧
        b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) ∧
          unitBallCenter b ∈ contourInt k hk γ := by
  classical simp [interiorMinusZeroBalls_def]

/-- Exact $\partial_0^-$ identity including `interiorMinusZeroBalls`. -/
theorem card_boundaryMinusBalls_zero_eq_add_imp_add_interior {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    (boundaryMinusBalls k n σ 0).card =
      (boundaryMinusBalls k n (contourErase k hk γ σ) 0).card +
        (impMinusBalls k hk γ 0).card + (interiorMinusZeroBalls k n hk γ σ).card := by
  classical
  let σ' := contourErase k hk γ σ
  have himp := impMinusBalls_eq_filter_boundaryMinusBalls hk hplus hγ (i := 0)
  have hsplit1 := Finset.card_filter_add_card_filter_not
    (s := boundaryMinusBalls k n σ 0)
    (p := fun b ↦ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)))
  rw [← himp] at hsplit1
  let R := (boundaryMinusBalls k n σ 0).filter
    (fun b ↦ ¬ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)))
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := R) (p := fun b ↦ unitBallCenter b ∈ contourInt k hk γ)
  have hR_int : R.filter (fun b ↦ unitBallCenter b ∈ contourInt k hk γ) =
      interiorMinusZeroBalls k n hk γ σ := by
    ext b
    simp [R, mem_interiorMinusZeroBalls_iff, and_comm, and_left_comm, and_assoc]
  have hR_ext : R.filter (fun b ↦ ¬ unitBallCenter b ∈ contourInt k hk γ) =
      boundaryMinusBalls k n σ' 0 := by
    ext b
    rw [Finset.mem_filter, Finset.mem_filter, mem_boundaryMinusBalls_iff,
      mem_boundaryMinusBalls_iff]
    constructor
    · rintro ⟨⟨⟨hdom, hc, hcnt⟩, hnot_supp⟩, hnot_int⟩
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦ by
        have hf : σ (unitBallCenter b) = false := hc
        rw [← contourToSpinConfig_configContours hk hplus, contourToSpinConfig_eq_false_iff] at hf
        obtain ⟨γ', hγ', hcγ'⟩ := hf
        have hne : γ ≠ γ' := fun heq ↦ hnot_int (heq ▸ hcγ')
        exact notMem_contourInt_other_of_mem_ball hk hγ hγ' hne hx_b hx_int
          (unitBallCenter b) hc_b hcγ'
      have hσ_eq : ∀ x ∈ b.1, σ' x = σ x := fun x hx ↦ contourErase_of_notMem σ (hdisj x hx)
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      exact ⟨hdom, (hσ_eq _ hc_b).trans hc, hcnt_eq.trans hcnt⟩
    · rintro ⟨hdom, hc', hcnt'⟩
      have hc_b : unitBallCenter b ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _
      have hdisj : ∀ x ∈ b.1, x ∉ contourInt k hk γ := fun x hx_b hx_int ↦ by
        have hall := erase_all_true_of_mem_ball_int hk hplus hγ hx_b hx_int (unitBallCenter b) hc_b
        change σ' (unitBallCenter b) = true at hall
        simp [hc'] at hall
      have hσ_eq : ∀ x ∈ b.1, σ x = σ' x := fun x hx ↦ (contourErase_of_notMem σ (hdisj x hx)).symm
      have hcnt_eq := flippedNeighborCount_eq_of_eq_on_unitBall hσ_eq
      have hnot_supp : b ∉ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
        intro hb_supp
        have hc_s : σ (unitBallCenter b) = false := (hσ_eq _ hc_b).trans hc'
        have hall := boundary_disjoint_of_ballDomain_supp hk hplus hγ hb_supp
          ⟨unitBallCenter b, hc_b, hc_s⟩ (unitBallCenter b) hc_b
        change σ' (unitBallCenter b) = true at hall
        simp [hc'] at hall
      exact ⟨⟨⟨hdom, (hσ_eq _ hc_b).trans hc', hcnt_eq.trans hcnt'⟩, hnot_supp⟩, hdisj _ hc_b⟩
  rw [hR_int, hR_ext] at hsplit2
  dsimp only [σ', R] at hsplit1 hsplit2
  omega

/-- **Repaired Lemma 6 ($\partial_0^-$ inequality)** (`arXiv:2303.03045`, Sec. 5):
$|\partial_0^-(\sigma_n)| \ge |\partial_0^-(\chi_\gamma(\sigma_n))| + |\gamma_0^-|$. -/
theorem card_boundaryMinusBalls_zero_ge {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    (boundaryMinusBalls k n (contourErase k hk γ σ) 0).card + (impMinusBalls k hk γ 0).card ≤
      (boundaryMinusBalls k n σ 0).card := by
  have heq := card_boundaryMinusBalls_zero_eq_add_imp_add_interior hk hplus hγ
  omega

private lemma energyLevel_true_zero_eq_min {k : ℕ} {J₁ J₂ α : ℝ}
    (hJ1 : J₁ < 0) (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α < 0) :
    energyLevel k J₁ J₂ α true 0 = minEnergyLevel k J₁ J₂ α := by
  rw [← mem_paramRegion_iff (J := (J₁, J₂, α)), mem_paramRegion_zero_iff]
  exact ⟨hJ1.le, hJ12.le, by simp [hα.le]⟩

private lemma energyLevel_ne_min_of_peierls_plus {k : ℕ} {J₁ J₂ α : ℝ}
    (hJ1 : J₁ < 0) (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α < 0)
    {s : Bool} {i : ℕ} (hi : i ≤ k + 1) (hne : (s, i) ≠ (true, 0)) :
    peierlsGap k J₁ J₂ α ≤ energyLevel k J₁ J₂ α s i - energyLevel k J₁ J₂ α true 0 := by
  have hmin := energyLevel_true_zero_eq_min hJ1 hJ12 hα
  rw [hmin]
  apply peierlsGap_le_sub hi
  rw [← hmin]
  intro heq
  rcases eq_or_ne s true with rfl | hs
  · have hi0 : i ≠ 0 := fun h0 ↦ hne (Prod.ext rfl h0)
    have hpos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
    have hdiff : energyLevel k J₁ J₂ α true i - energyLevel k J₁ J₂ α true 0 =
        (i : ℝ) * (-J₁ + 2 * ((i : ℝ) - k - 1) * J₂) := by
      simp only [energyLevel_def]; ring
    have hle : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hi0
    have hfac : 0 < -J₁ + 2 * ((i : ℝ) - k - 1) * J₂ := by
      by_cases hJ2 : 0 ≤ J₂
      · nlinarith
      · have hJ2_neg : J₂ ≤ 0 := by linarith
        nlinarith [show (i : ℝ) - k - 1 ≤ 0 by linarith]
    linarith [mul_pos hpos hfac]
  · have hs_f : s = false := by cases s <;> simp_all
    subst hs_f
    have hle_same : energyLevel k J₁ J₂ α true 0 ≤ energyLevel k J₁ J₂ α true i := by
      rw [hmin]; exact minEnergyLevel_le k J₁ J₂ α true hi
    have hdiff_spin : energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true i = -2 * α := by
      simp only [energyLevel_def, isingSpin_true, isingSpin_false]; ring
    linarith

private lemma card_impBalls_eq_sum {k : ℕ} (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    (impBalls k hk γ).card =
      ∑ i ∈ Finset.Icc 1 (k + 1), (impPlusBalls k hk γ i).card +
        ∑ i ∈ Finset.Icc 0 (k + 1), (impMinusBalls k hk γ i).card := by
  classical
  have hdisjP : (Finset.Icc 1 (k + 1) : Set ℕ).PairwiseDisjoint (impPlusBalls k hk γ) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_impPlusBalls_iff] at hb1 hb2
    exact hij (hb1.2.2.symm.trans hb2.2.2)
  have hdisjM : (Finset.Icc 0 (k + 1) : Set ℕ).PairwiseDisjoint (impMinusBalls k hk γ) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb1 hb2
    rw [mem_impMinusBalls_iff] at hb1 hb2
    exact hij (hb1.2.2.symm.trans hb2.2.2)
  have hdisjPM : Disjoint ((Finset.Icc 1 (k + 1)).biUnion (impPlusBalls k hk γ))
      ((Finset.Icc 0 (k + 1)).biUnion (impMinusBalls k hk γ)) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [Finset.mem_biUnion] at hb1 hb2
    obtain ⟨_, _, h1⟩ := hb1
    obtain ⟨_, _, h2⟩ := hb2
    rw [mem_impPlusBalls_iff] at h1
    rw [mem_impMinusBalls_iff] at h2
    simp [h1.2.1] at h2
  change ((Finset.Icc 1 (k + 1)).biUnion (impPlusBalls k hk γ) ∪
    (Finset.Icc 0 (k + 1)).biUnion (impMinusBalls k hk γ)).card = _
  rw [Finset.card_union_of_disjoint hdisjPM, Finset.card_biUnion hdisjP,
    Finset.card_biUnion hdisjM]

/-- Energy drop across contour erasure $\chi_\gamma$ for $(J_1, J_2, \alpha) \in \mathrm{int}\,
A_{+,0}$: $H_n(\sigma_n) - H_n(\chi_\gamma(\sigma_n)) \ge \lambda_0 |\gamma|$. -/
theorem finiteVolPlusHam_sub_contourErase_ge {k n : ℕ} (hk : 1 ≤ k) {J₁ J₂ α : ℝ}
    (hJ1 : J₁ < 0) (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α < 0)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ) ≤
      finiteVolPlusHam k n J₁ J₂ α σ -
        finiteVolPlusHam k n J₁ J₂ α (contourErase k hk γ σ) := by
  have hplus' := (configContours_contourErase hk hplus hγ).1
  rw [finiteVolPlusHam_eq_contour_rep J₁ J₂ α hplus,
    finiteVolPlusHam_eq_contour_rep J₁ J₂ α hplus']
  have hlam : 0 < peierlsGap k J₁ J₂ α := peierlsGap_pos hJ1 hJ12 hα.ne
  have hP : ∑ i ∈ Finset.Icc 1 (k + 1),
      peierlsGap k J₁ J₂ α * ((impPlusBalls k hk γ i).card : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (energyLevel k J₁ J₂ α true i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryPlusBalls k n σ i).card : ℝ) -
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (energyLevel k J₁ J₂ α true i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryPlusBalls k n (contourErase k hk γ σ) i).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    have hcard := card_boundaryPlusBalls_eq_add_imp hk hi_bounds.1 hplus hγ (i := i)
    have hdiff_card : ((boundaryPlusBalls k n σ i).card : ℝ) -
        ((boundaryPlusBalls k n (contourErase k hk γ σ) i).card : ℝ) =
        ((impPlusBalls k hk γ i).card : ℝ) := by
      have hreal : ((boundaryPlusBalls k n (contourErase k hk γ σ) i).card : ℝ) +
          ((impPlusBalls k hk γ i).card : ℝ) = ((boundaryPlusBalls k n σ i).card : ℝ) := by
        exact_mod_cast hcard.symm
      linarith
    have hgap := energyLevel_ne_min_of_peierls_plus hJ1 hJ12 hα hi_bounds.2 (s := true)
      (by intro h; have := congrArg Prod.snd h; omega)
    calc peierlsGap k J₁ J₂ α * ((impPlusBalls k hk γ i).card : ℝ)
      _ ≤ (energyLevel k J₁ J₂ α true i - energyLevel k J₁ J₂ α true 0) *
          ((impPlusBalls k hk γ i).card : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
      _ = _ := by rw [← hdiff_card]; ring
  have hM : ∑ i ∈ Finset.Icc 0 (k + 1),
      peierlsGap k J₁ J₂ α * ((impMinusBalls k hk γ i).card : ℝ) ≤
      ∑ i ∈ Finset.Icc 0 (k + 1),
        (energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryMinusBalls k n σ i).card : ℝ) -
      ∑ i ∈ Finset.Icc 0 (k + 1),
        (energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0) *
          ((boundaryMinusBalls k n (contourErase k hk γ σ) i).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    have hgap := energyLevel_ne_min_of_peierls_plus hJ1 hJ12 hα hi_bounds.2 (s := false)
      (by simp)
    have hdiff_ge : ((impMinusBalls k hk γ i).card : ℝ) ≤
        ((boundaryMinusBalls k n σ i).card : ℝ) -
        ((boundaryMinusBalls k n (contourErase k hk γ σ) i).card : ℝ) := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have hle : ((boundaryMinusBalls k n (contourErase k hk γ σ) 0).card : ℝ) +
            ((impMinusBalls k hk γ 0).card : ℝ) ≤ ((boundaryMinusBalls k n σ 0).card : ℝ) := by
          exact_mod_cast card_boundaryMinusBalls_zero_ge hk hplus hγ
        linarith
      · have heq := card_boundaryMinusBalls_eq_add_imp_of_pos hk hipos hplus hγ (i := i)
        have hreal : ((boundaryMinusBalls k n (contourErase k hk γ σ) i).card : ℝ) +
            ((impMinusBalls k hk γ i).card : ℝ) = ((boundaryMinusBalls k n σ i).card : ℝ) := by
          exact_mod_cast heq.symm
        linarith
    have hgap_nonneg : 0 ≤ energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0 :=
      hlam.le.trans hgap
    calc peierlsGap k J₁ J₂ α * ((impMinusBalls k hk γ i).card : ℝ)
      _ ≤ (energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0) *
          ((impMinusBalls k hk γ i).card : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
      _ ≤ (energyLevel k J₁ J₂ α false i - energyLevel k J₁ J₂ α true 0) *
          (((boundaryMinusBalls k n σ i).card : ℝ) -
            ((boundaryMinusBalls k n (contourErase k hk γ σ) i).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff_ge hgap_nonneg
      _ = _ := by ring
  have hlen : peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ) =
      ∑ i ∈ Finset.Icc 1 (k + 1), peierlsGap k J₁ J₂ α * ((impPlusBalls k hk γ i).card : ℝ) +
        ∑ i ∈ Finset.Icc 0 (k + 1), peierlsGap k J₁ J₂ α * ((impMinusBalls k hk γ i).card : ℝ) := by
    rw [contourLen_def, card_impBalls_eq_sum hk γ]
    push_cast
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  linarith

/-- Partition function $Z_n^+(\beta) = \sum_{\tilde{\sigma}_n} \exp(-\beta H_n(\tilde{\sigma}_n))$
over $+1$-boundary finite-volume configurations on $V_n$. -/
noncomputable def plusVolPartition (k n : ℕ) (J₁ J₂ α β : ℝ) : ℝ := by
  classical
  exact ∑ σ : cayleyBall k n → Bool,
    Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))

/-- Strict positivity of `plusVolPartition`. -/
theorem plusVolPartition_pos (k n : ℕ) (J₁ J₂ α β : ℝ) :
    0 < plusVolPartition k n J₁ J₂ α β := by
  classical
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma fintype_sum_congr_inst {α : Type*} (inst₁ inst₂ : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α inst₁) f = @Finset.sum α ℝ _ (@Finset.univ α inst₂) f := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

private lemma plusVolPartition_eq_internal (k n : ℕ) (J₁ J₂ α β : ℝ) :
    plusVolPartition k n J₁ J₂ α β = by
      classical
      exact ∑ σ : cayleyBall k n → Bool,
        Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ)) := rfl

/-- Finite-sum formula for `plusVolPartition` independent of the `Fintype` instance on
`cayleyBall k n → Bool`. -/
theorem plusVolPartition_eq_sum (k n : ℕ) (J₁ J₂ α β : ℝ)
    [inst : Fintype (cayleyBall k n → Bool)] :
    plusVolPartition k n J₁ J₂ α β =
      ∑ σ : cayleyBall k n → Bool,
        Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ)) :=
  (plusVolPartition_eq_internal k n J₁ J₂ α β).trans (fintype_sum_congr_inst _ inst _)

/-- Contour probability $p_+(\gamma)$ (`main.tex` Eq. 22). -/
noncomputable def contourProb (k n : ℕ) (J₁ J₂ α β : ℝ)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : ℝ := by
  classical
  exact (∑ σ ∈ Finset.univ.filter (fun σ : cayleyBall k n → Bool ↦
      γ ∈ configContours k n (extendPlusConfig k n σ)),
    Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))) /
    plusVolPartition k n J₁ J₂ α β

private lemma contourProb_eq_internal (k n : ℕ) (J₁ J₂ α β : ℝ)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    contourProb k n J₁ J₂ α β γ = by
      classical
      exact (∑ σ ∈ Finset.univ.filter (fun σ : cayleyBall k n → Bool ↦
          γ ∈ configContours k n (extendPlusConfig k n σ)),
        Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))) /
        plusVolPartition k n J₁ J₂ α β := rfl

/-- Ratio formula for `contourProb` independent of the `Fintype` instance on
`cayleyBall k n → Bool`. -/
theorem contourProb_eq_div (k n : ℕ) (J₁ J₂ α β : ℝ)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) [inst : Fintype (cayleyBall k n → Bool)]
    [DecidablePred fun σ : cayleyBall k n → Bool ↦
      γ ∈ configContours k n (extendPlusConfig k n σ)] :
    contourProb k n J₁ J₂ α β γ =
      (∑ σ ∈ Finset.univ.filter (fun σ : cayleyBall k n → Bool ↦
          γ ∈ configContours k n (extendPlusConfig k n σ)),
        Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))) /
        plusVolPartition k n J₁ J₂ α β := by
  refine (contourProb_eq_internal k n J₁ J₂ α β γ).trans ?_
  congr 1
  simp only [Finset.sum_filter]
  refine (fintype_sum_congr_inst _ inst _).trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : γ ∈ configContours k n (extendPlusConfig k n σ) <;> simp [h]

/-- **Lemma 5** (`arXiv:2303.03045`, Sec. 5, Eq. 23): for $(J_1, J_2, \alpha) \in
\mathrm{int}\, A_{+,0}$ and $\beta \ge 0$, every contour $\gamma$ satisfies
$p_+(\gamma) \le \exp(-\beta \lambda_0 |\gamma|)$. -/
theorem lemma5_peierls_contourProb_le {k n : ℕ} (hk : 1 ≤ k) {J₁ J₂ α β : ℝ}
    (hJ1 : J₁ < 0) (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α < 0) (hβ : 0 ≤ β)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    contourProb k n J₁ J₂ α β γ ≤
      Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) := by
  classical
  let Ωγ : Finset (cayleyBall k n → Bool) :=
    Finset.univ.filter fun σ ↦ γ ∈ configContours k n (extendPlusConfig k n σ)
  let χ : (cayleyBall k n → Bool) → (cayleyBall k n → Bool) := fun σ x ↦
    contourErase k hk γ (extendPlusConfig k n σ) x.1
  have hχ_ext : ∀ σ : cayleyBall k n → Bool,
      extendPlusConfig k n (χ σ) = contourErase k hk γ (extendPlusConfig k n σ) := by
    intro σ
    ext x
    by_cases hx : x ∈ cayleyBall k n
    · simp [χ, extendPlusConfig_of_mem _ hx]
    · simp only [extendPlusConfig_of_notMem _ hx]
      by_cases hxγ : x ∈ contourInt k hk γ
      · exact (contourErase_of_mem _ hxγ).symm
      · rw [contourErase_of_notMem _ hxγ, extendPlusConfig_of_notMem _ hx]
  have hχ_inj : Set.InjOn χ (Ωγ : Set (cayleyBall k n → Bool)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 : γ ∈ configContours k n (extendPlusConfig k n σ₁) := (Finset.mem_filter.mp hσ₁).2
    have h2 : γ ∈ configContours k n (extendPlusConfig k n σ₂) := (Finset.mem_filter.mp hσ₂).2
    have hp1 : ∀ x ∉ cayleyBall k n, extendPlusConfig k n σ₁ x = true :=
      fun _ hx ↦ extendPlusConfig_of_notMem _ hx
    have hp2 : ∀ x ∉ cayleyBall k n, extendPlusConfig k n σ₂ x = true :=
      fun _ hx ↦ extendPlusConfig_of_notMem _ hx
    have hc1 := (configContours_contourErase hk hp1 h1).2
    have hc2 := (configContours_contourErase hk hp2 h2).2
    have hce : configContours k n (contourErase k hk γ (extendPlusConfig k n σ₁)) =
        configContours k n (contourErase k hk γ (extendPlusConfig k n σ₂)) := by
      rw [← hχ_ext σ₁, ← hχ_ext σ₂, heq]
    rw [hc1, hc2] at hce
    have hτ_eq : configContours k n (extendPlusConfig k n σ₁) =
        configContours k n (extendPlusConfig k n σ₂) := by
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hce]
    have hext_eq : extendPlusConfig k n σ₁ = extendPlusConfig k n σ₂ := by
      rw [← contourToSpinConfig_configContours hk hp1,
        ← contourToSpinConfig_configContours hk hp2, hτ_eq]
    exact extendPlusConfig_injective k n hext_eq
  have hterm : ∀ σ ∈ Ωγ,
      Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ)) ≤
        Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
          Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n (χ σ))) := by
    intro σ hσ
    have hγσ : γ ∈ configContours k n (extendPlusConfig k n σ) := (Finset.mem_filter.mp hσ).2
    have hp : ∀ x ∉ cayleyBall k n, extendPlusConfig k n σ x = true :=
      fun _ hx ↦ extendPlusConfig_of_notMem _ hx
    have hdrop := finiteVolPlusHam_sub_contourErase_ge hk hJ1 hJ12 hα hp hγσ
    rw [hχ_ext σ, ← Real.exp_add, Real.exp_le_exp]
    have hmul : β * (peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) ≤
        β * (finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ) -
          finiteVolPlusHam k n J₁ J₂ α (contourErase k hk γ (extendPlusConfig k n σ))) :=
      mul_le_mul_of_nonneg_left hdrop hβ
    linarith
  have hsum_le : ∑ σ ∈ Ωγ,
      Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ)) ≤
      Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
        plusVolPartition k n J₁ J₂ α β := by
    calc ∑ σ ∈ Ωγ, Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))
      _ ≤ ∑ σ ∈ Ωγ, Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
            Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n (χ σ))) :=
        Finset.sum_le_sum hterm
      _ = Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
            ∑ σ ∈ Ωγ, Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n (χ σ))) :=
        (Finset.mul_sum _ _ _).symm
      _ = Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
            ∑ σ' ∈ Ωγ.image χ,
              Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ')) := by
        rw [Finset.sum_image hχ_inj]
      _ ≤ Real.exp (-β * peierlsGap k J₁ J₂ α * (contourLen k hk γ : ℝ)) *
            plusVolPartition k n J₁ J₂ α β := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ (Real.exp_pos _).le
  change (∑ σ ∈ Ωγ, Real.exp (-β * finiteVolPlusHam k n J₁ J₂ α (extendPlusConfig k n σ))) /
    plusVolPartition k n J₁ J₂ α β ≤ _
  exact (div_le_iff₀ (plusVolPartition_pos k n J₁ J₂ α β)).mpr hsum_le

end RepairedLemma6AndLemma5

section GenuineCarrierErrata

/-- **Erratum 1 (`main.tex` line 553)**: on $\Gamma^2$, distinct isolated singletons $\{1\}$ and
$\{a_0 a_1\}$ both yield $D_{\mathrm{edge}} = \emptyset$ under the literal edge-neighborhood
formula (`rawEdgeNeighborhood`), whereas the vertex-edge boundary `edgeBoundary 2` distinguishes
them with cardinality $3$. -/
theorem erratum_rawEdgeNeighborhood_singleton :
    ({(1 : CayleyGroup 2)} : Finset (CayleyGroup 2)) ≠
        {cayleyGen 2 0 * cayleyGen 2 1} ∧
      rawEdgeNeighborhood 2 {(1 : CayleyGroup 2)} =
        rawEdgeNeighborhood 2 {cayleyGen 2 0 * cayleyGen 2 1} ∧
      edgeBoundary 2 {(1 : CayleyGroup 2)} ≠
        edgeBoundary 2 {cayleyGen 2 0 * cayleyGen 2 1} ∧
      (edgeBoundary 2 {(1 : CayleyGroup 2)}).card = 3 := by
  have hne_pt : (1 : CayleyGroup 2) ≠ cayleyGen 2 0 * cayleyGen 2 1 := by
    intro heq
    have hmul : cayleyGen 2 0 = cayleyGen 2 1 := by
      have := congrArg (cayleyGen 2 0 * ·) heq
      simp [← mul_assoc] at this
    have h01 : (0 : Fin 3) = 1 := cayleyGen_inj.mp hmul
    revert h01
    decide
  have hne_set : ({(1 : CayleyGroup 2)} : Finset (CayleyGroup 2)) ≠
      {cayleyGen 2 0 * cayleyGen 2 1} := by
    intro heq
    exact hne_pt (Finset.singleton_injective heq)
  refine ⟨hne_set, ?_, fun heq ↦ hne_set (edgeBoundary_injective (by decide) heq),
    card_edgeBoundary_singleton 2 1⟩
  rw [rawEdgeNeighborhood_singleton_eq_empty, rawEdgeNeighborhood_singleton_eq_empty]

private lemma isContour_singleton_edgeBoundary {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (CayleyGroup k)} (hne : S.Nonempty) (hconn : treeInducedConnected k S) :
    IsContour k hk {edgeBoundary k S} ∧
      contourInt k hk {edgeBoundary k S} = S ∧
      contourSupp {edgeBoundary k S} = edgeBoundary k S := by
  have hγc : IsContour k hk {edgeBoundary k S} := by
    refine ⟨Finset.singleton_nonempty _, fun T hT ↦ ?_, fun T₁ h1 T₂ h2 hne12 ↦ ?_,
        fun T₁ h1 T₂ h2 ↦ ?_⟩
    · rw [Finset.mem_singleton] at hT
      subst hT
      rw [edgeCutInterior_edgeBoundary hk]
      exact ⟨hne, hconn, rfl⟩
    · rw [Finset.mem_singleton] at h1 h2
      exact absurd (h1.trans h2.symm) hne12
    · rw [Finset.mem_singleton] at h1 h2
      subst h1; subst h2
      exact Relation.ReflTransGen.refl
  have hInt : contourInt k hk {edgeBoundary k S} = S := by
    rw [hγc.contourInt_eq_biUnion.1, Finset.singleton_biUnion, edgeCutInterior_edgeBoundary hk]
  have hsupp : contourSupp {edgeBoundary k S} = edgeBoundary k S := by
    rw [← hγc.contourInt_eq_biUnion.2, hInt]
  exact ⟨hγc, hInt, hsupp⟩

private lemma treeInducedConnected_cayleyBall (k n : ℕ) :
    treeInducedConnected k (cayleyBall k n) := by
  rw [treeInducedConnected_def]
  let S := cayleyBall k n
  have hreach : ∀ (m : ℕ) (w : CayleyGroup k), cayleyWordLen w = m → (hw : w ∈ S) →
      ((cayleyTree k).induce (S : Set (CayleyGroup k))).Reachable
        ⟨1, one_mem_cayleyBall k n⟩ ⟨w, hw⟩ := by
    intro m
    induction m with
    | zero =>
      intro w hm hw
      obtain rfl : w = 1 := cayleyWordLen_eq_zero_iff.mp hm
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro w hm hw
      have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hm
      have hpred_len := cayleyPred_wordLen_add_one hw1
      have hw_le : cayleyWordLen w ≤ n := mem_cayleyBall_iff.mp hw
      have hpred_S : cayleyPred hw1 ∈ S := mem_cayleyBall_iff.mpr (by omega)
      have hstep : ((cayleyTree k).induce (S : Set (CayleyGroup k))).Adj
          ⟨cayleyPred hw1, hpred_S⟩ ⟨w, hw⟩ := (cayleyPred_adj hw1).symm
      exact (ih (cayleyPred hw1) (by omega) hpred_S).trans (SimpleGraph.Adj.reachable hstep)
  refine @SimpleGraph.Connected.mk _ _
    (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hreach (cayleyWordLen u) u rfl hu).symm.trans
      (hreach (cayleyWordLen v) v rfl hv))
    ⟨⟨1, one_mem_cayleyBall k n⟩⟩

private lemma edgeBoundary_cayleyBall_vertices_subset {k n : ℕ} :
    edgeFinsetVertices (edgeBoundary k (cayleyBall k n)) ⊆ cayleyBall k (n + 1) := by
  intro x hx
  rw [mem_edgeFinsetVertices_iff] at hx
  obtain ⟨e, he, hxe⟩ := hx
  obtain ⟨hadj, u, hu, _, _, rfl⟩ := mem_edgeBoundary_iff.mp he
  rw [SimpleGraph.mem_edgeSet] at hadj
  rw [mem_cayleyBall_iff] at hu ⊢
  rcases Sym2.mem_iff.mp hxe with rfl | rfl
  · omega
  · rcases cayleyTree_adj_wordLen_cases hadj with hinc | hdec <;> omega

private lemma nested_cayleyBall_contour_collapse (k n₁ n₂ : ℕ) (hk : 1 ≤ k)
    (hsep : n₁ + 4 ≤ n₂) :
    let γ₁ : Finset (Finset (Sym2 (CayleyGroup k))) := {edgeBoundary k (cayleyBall k n₁)}
    let γ₂ : Finset (Finset (Sym2 (CayleyGroup k))) := {edgeBoundary k (cayleyBall k n₂)}
    let τ : Finset (Finset (Finset (Sym2 (CayleyGroup k)))) := {γ₁, γ₂}
    γ₁ ≠ γ₂ ∧
      (∀ γ ∈ τ, IsContour k hk γ) ∧
      (∀ γ ∈ τ, edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n₂ + 1)) ∧
      (∀ g₁ ∈ τ, ∀ g₂ ∈ τ, g₁ ≠ g₂ → 2 < edgeSetDist k (contourSupp g₁) (contourSupp g₂)) ∧
      configContours k n₂ (contourToSpinConfig k hk τ) ≠ τ := by
  intro γ₁ γ₂ τ
  obtain ⟨h1c, hInt1, hsupp1⟩ := isContour_singleton_edgeBoundary hk
    ⟨1, one_mem_cayleyBall k n₁⟩ (treeInducedConnected_cayleyBall k n₁)
  obtain ⟨h2c, hInt2, hsupp2⟩ := isContour_singleton_edgeBoundary hk
    ⟨1, one_mem_cayleyBall k n₂⟩ (treeInducedConnected_cayleyBall k n₂)
  change IsContour k hk γ₁ at h1c
  change IsContour k hk γ₂ at h2c
  change contourInt k hk γ₁ = cayleyBall k n₁ at hInt1
  change contourInt k hk γ₂ = cayleyBall k n₂ at hInt2
  change contourSupp γ₁ = edgeBoundary k (cayleyBall k n₁) at hsupp1
  change contourSupp γ₂ = edgeBoundary k (cayleyBall k n₂) at hsupp2
  have hne12 : γ₁ ≠ γ₂ := by
    intro heq
    have hball : cayleyBall k n₁ = cayleyBall k n₂ := by
      rw [← hInt1, ← hInt2, heq]
    obtain ⟨w, hw⟩ := exists_cayleyWordLen_eq hk n₂
    have hwn2 : w ∈ cayleyBall k n₂ := mem_cayleyBall_iff.mpr (by omega)
    rw [← hball, mem_cayleyBall_iff] at hwn2
    omega
  have hdist12 : 2 < edgeSetDist k (contourSupp γ₁) (contourSupp γ₂) := by
    by_contra hle
    have hle2 : edgeSetDist k (contourSupp γ₁) (contourSupp γ₂) ≤ 2 := by omega
    obtain ⟨x, hx, y, hy, hdxy⟩ :=
      (edgeSetDist_le_iff h1c.supp_nonempty h2c.supp_nonempty 2).mp hle2
    rw [hsupp1, mem_edgeFinsetVertices_iff] at hx
    rw [hsupp2, mem_edgeFinsetVertices_iff] at hy
    obtain ⟨e₁, he₁, hxe⟩ := hx
    obtain ⟨e₂, he₂, hye⟩ := hy
    obtain ⟨hadj₁, u₁, hu₁, _, _, rfl⟩ := mem_edgeBoundary_iff.mp he₁
    obtain ⟨hadj₂, u₂, hu₂, v₂, hv₂, rfl⟩ := mem_edgeBoundary_iff.mp he₂
    rw [SimpleGraph.mem_edgeSet] at hadj₁ hadj₂
    rw [mem_cayleyBall_iff] at hu₁ hu₂ hv₂
    have hx_le : cayleyWordLen x ≤ n₁ + 1 := by
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · omega
      · rcases cayleyTree_adj_wordLen_cases hadj₁ with hinc | hdec <;> omega
    have hy_ge : n₂ ≤ cayleyWordLen y := by
      have hlen_v2 : cayleyWordLen v₂ = cayleyWordLen u₂ + 1 := by
        rcases cayleyTree_adj_wordLen_cases hadj₂ with h | h <;> omega
      rcases Sym2.mem_iff.mp hye with rfl | rfl <;> omega
    have htri := (cayleyTree_connected k).dist_triangle (u := 1) (v := x) (w := y)
    rw [← cayleyWordLen_eq_dist x, ← cayleyWordLen_eq_dist y] at htri
    omega
  refine ⟨hne12, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> assumption
  · rw [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl
    · rw [hsupp1]
      exact edgeBoundary_cayleyBall_vertices_subset.trans (cayleyBall_mono (by omega))
    · rw [hsupp2]
      exact edgeBoundary_cayleyBall_vertices_subset
  · rw [Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hdist12
    · rw [edgeSetDist_comm]; exact hdist12
    · exact absurd rfl hne
  · have hsingle : IsContourConfig k n₂ hk {γ₂} :=
      ⟨fun _ h ↦ (Finset.mem_singleton.mp h) ▸ h2c,
       fun _ h ↦ (Finset.mem_singleton.mp h) ▸ (hsupp2 ▸ edgeBoundary_cayleyBall_vertices_subset),
       fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
         (Finset.mem_singleton.mp h2).symm) hne,
       fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
         (Finset.mem_singleton.mp h2).symm) hne⟩
    have hspin_eq : contourToSpinConfig k hk τ = contourToSpinConfig k hk {γ₂} := by
      ext x
      have hsub12 : contourInt k hk γ₁ ⊆ contourInt k hk γ₂ := by
        rw [hInt1, hInt2]; exact cayleyBall_mono (by omega)
      cases h : contourToSpinConfig k hk {γ₂} x
      · rw [contourToSpinConfig_eq_false_iff] at h ⊢
        obtain ⟨g, hg, hxg⟩ := h
        rw [Finset.mem_singleton] at hg
        subst hg
        exact ⟨γ₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hxg⟩
      · by_contra hne
        have hf : contourToSpinConfig k hk τ x = false := by
          cases h' : contourToSpinConfig k hk τ x <;> simp_all
        rw [contourToSpinConfig_eq_false_iff] at hf
        obtain ⟨g, hg, hxg⟩ := hf
        rw [Finset.mem_insert, Finset.mem_singleton] at hg
        have hx2 : x ∈ contourInt k hk γ₂ := by
          rcases hg with rfl | rfl
          · exact hsub12 hxg
          · exact hxg
        have h2f := contourToSpinConfig_eq_false_iff.mpr ⟨γ₂, Finset.mem_singleton_self _, hx2⟩
        simp [h] at h2f
    rw [hspin_eq, configContours_contourToSpinConfig hsingle]
    intro heq
    have hmem : γ₁ ∈ ({γ₂} : Finset _) := by
      rw [heq]
      exact Finset.mem_insert_self _ _
    exact hne12 (Finset.mem_singleton.mp hmem)

/-- **Erratum 2 (`main.tex` lines 571–576)**: properties (i) and (ii) alone (without interior
disjointness) admit nested contours $\gamma_1$ ($\mathrm{Int}\,\gamma_1 = V_0$) and $\gamma_2$
($\mathrm{Int}\,\gamma_2 = V_4$) in $V_{4+1}$ with $\mathrm{dist}(\gamma_1, \gamma_2) > 2$,
yet the spin configuration $\sigma_\tau$ generates only $\{\gamma_2\} \ne \{\gamma_1, \gamma_2\}$.
-/
theorem erratum_nested_contour_collapse :
    let γ₁ : Finset (Finset (Sym2 (CayleyGroup 2))) := {edgeBoundary 2 (cayleyBall 2 0)}
    let γ₂ : Finset (Finset (Sym2 (CayleyGroup 2))) := {edgeBoundary 2 (cayleyBall 2 4)}
    let τ : Finset (Finset (Finset (Sym2 (CayleyGroup 2)))) := {γ₁, γ₂}
    γ₁ ≠ γ₂ ∧
      (∀ γ ∈ τ, IsContour 2 (by decide) γ) ∧
      (∀ γ ∈ τ, edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall 2 (4 + 1)) ∧
      (∀ g₁ ∈ τ, ∀ g₂ ∈ τ, g₁ ≠ g₂ → 2 < edgeSetDist 2 (contourSupp g₁) (contourSupp g₂)) ∧
      configContours 2 4 (contourToSpinConfig 2 (by decide) τ) ≠ τ :=
  nested_cayleyBall_contour_collapse 2 0 4 (by decide) (by omega)

private lemma cayleyWordLen_gen0_mul_gen1 :
    cayleyWordLen (cayleyGen 2 0 * cayleyGen 2 1) = 2 := by
  rw [cayleyWordLen_def, cayleyGen_def, cayleyGen_def]
  rcases Group.toWord_involutionGen_mul (0 : Fin 3) (Group.involutionGen (1 : Fin 3)) with
    ⟨hfst, _⟩ | ⟨_, _, h2⟩
  · simp only [Group.toWord_involutionGen_toList, Monoid.CoprodI.Word.fstIdx,
      List.head?_cons, Option.map_some, Option.some.injEq] at hfst
    exact absurd hfst (by decide)
  · rw [Group.wordLen_involutionGen] at h2
    exact h2

private lemma boundaryPlusBalls_const_true (k n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    boundaryPlusBalls k n (fun _ ↦ true) i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_boundaryPlusBalls_iff] at hb
  have hcnt := hb.2.2
  have hzero : flippedNeighborCount k (fun _ : CayleyGroup k ↦ true) (unitBallCenter b) = 0 := by
    simp [flippedNeighborCount_def]
  omega

private lemma boundaryMinusBalls_const_true (k n i : ℕ) :
    boundaryMinusBalls k n (fun _ ↦ true) i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [mem_boundaryMinusBalls_iff] at hb
  have hc := hb.2.1
  simp at hc

/-- **Erratum 3 (`main.tex` lines 587–590, Eq. 20)**: at $(J_1, J_2, \alpha) = (-2, -1, -1) \in
\mathrm{int}\, A_{+,0}$ and $n = 0$, $H_0(\sigma^+) = 4 U_{+,0} = -28$, whereas the formula of
Lemma 4 with $|M_{0+2}| \cdot U_{+,0}$ evaluates to $|M_2| \cdot U_{+,0} \ne -28$. -/
theorem erratum_lemma4_counterexample :
    ((-2 : ℝ), -1, -1) ∈ interior (paramRegion 2 true 0) ∧
      finiteVolPlusHam 2 0 (-2) (-1) (-1) (fun _ ↦ true) ≠
        ∑ i ∈ Finset.Icc 1 (2 + 1),
          (energyLevel 2 (-2) (-1) (-1) true i - energyLevel 2 (-2) (-1) (-1) true 0) *
            ((boundaryPlusBalls 2 0 (fun _ ↦ true) i).card : ℝ) +
        ∑ i ∈ Finset.Icc 0 (2 + 1),
          (energyLevel 2 (-2) (-1) (-1) false i - energyLevel 2 (-2) (-1) (-1) true 0) *
            ((boundaryMinusBalls 2 0 (fun _ ↦ true) i).card : ℝ) +
        ((ballDomain 2 (cayleyBall 2 (0 + 2))).card : ℝ) *
          energyLevel 2 (-2) (-1) (-1) true 0 := by
  have hint : ((-2 : ℝ), -1, -1) ∈ interior (paramRegion 2 true 0) := by
    have hmem : ((-2 : ℝ), -1, -1) ∈ peierlsParamSet := by
      rw [mem_peierlsParamSet_iff]; norm_num
    rw [← peierlsParamSet_eq_interior_union, Set.mem_union] at hmem
    rcases hmem with h | h
    · exact h
    · have hsub := interior_subset (s := paramRegion 2 false 0) h
      rw [paramRegion_two_false_zero] at hsub
      norm_num at hsub
  refine ⟨hint, ?_⟩
  have hrep := finiteVolPlusHam_eq_contour_rep (k := 2) (n := 0) (-2) (-1) (-1)
    (σ := fun _ ↦ true) (fun _ _ ↦ rfl)
  rw [hrep]
  have hstrict : (ballDomain 2 (cayleyBall 2 0)).card <
      (ballDomain 2 (cayleyBall 2 (0 + 2))).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (ballDomain_mono (cayleyBall_mono (by omega)))]
    let w : CayleyGroup 2 := cayleyGen 2 0 * cayleyGen 2 1
    refine ⟨unitBallEquiv (by decide) w, ?_, ?_⟩
    · rw [mem_ballDomain_iff]
      refine ⟨w, Finset.mem_inter.mpr ⟨by
        rw [unitBallEquiv_coe]; exact self_mem_unitBall 2 w, mem_cayleyBall_iff.mpr ?_⟩⟩
      exact cayleyWordLen_gen0_mul_gen1.le
    · rw [mem_ballDomain_iff]
      rintro ⟨x, hx⟩
      rw [Finset.mem_inter, unitBallEquiv_coe, mem_unitBall_iff, mem_cayleyBall_iff] at hx
      have hx1 : x = 1 := cayleyWordLen_eq_zero_iff.mp (by omega)
      subst hx1
      have hdist : (cayleyTree 2).dist w 1 = 2 := by
        rw [SimpleGraph.dist_comm, ← cayleyWordLen_eq_dist w]
        exact cayleyWordLen_gen0_mul_gen1
      omega
  have hu0 : energyLevel 2 (-2) (-1) (-1) true 0 = -7 := by
    simp [energyLevel_def, isingSpin_true]
    norm_num
  have hcast : ((ballDomain 2 (cayleyBall 2 0)).card : ℝ) <
      ((ballDomain 2 (cayleyBall 2 (0 + 2))).card : ℝ) := by exact_mod_cast hstrict
  have hsumP : ∑ i ∈ Finset.Icc 1 (2 + 1),
      (energyLevel 2 (-2) (-1) (-1) true i - energyLevel 2 (-2) (-1) (-1) true 0) *
        ((boundaryPlusBalls 2 0 (fun _ ↦ true) i).card : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [boundaryPlusBalls_const_true 2 0 (Finset.mem_Icc.mp hi).1,
      Finset.card_empty, Nat.cast_zero, mul_zero]
  have hsumM : ∑ i ∈ Finset.Icc 0 (2 + 1),
      (energyLevel 2 (-2) (-1) (-1) false i - energyLevel 2 (-2) (-1) (-1) true 0) *
        ((boundaryMinusBalls 2 0 (fun _ ↦ true) i).card : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [boundaryMinusBalls_const_true 2 0 i, Finset.card_empty, Nat.cast_zero, mul_zero]
  rw [hsumP, hsumM, hu0]
  linarith

private lemma lemma6_outside_omega_general (k n : ℕ) (hk : 1 ≤ k) :
    let γ : Finset (Finset (Sym2 (CayleyGroup k))) := {edgeBoundary k {1}}
    IsContour k hk γ ∧
      (boundaryPlusBalls k n (fun _ ↦ true) 1).card ≠
        (boundaryPlusBalls k n (contourErase k hk γ (fun _ ↦ true)) 1).card +
          (impPlusBalls k hk γ 1).card := by
  intro γ
  have hconn1 : treeInducedConnected k ({1} : Finset (CayleyGroup k)) := by
    rw [treeInducedConnected_def]
    refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_)
      ⟨⟨1, Finset.mem_singleton_self 1⟩⟩
    obtain rfl : a = 1 := Finset.mem_singleton.mp ha
    obtain rfl : b = 1 := Finset.mem_singleton.mp hb
    exact SimpleGraph.Reachable.refl _
  obtain ⟨hγc, hInt, hsupp⟩ :=
    isContour_singleton_edgeBoundary hk (Finset.singleton_nonempty (1 : CayleyGroup k)) hconn1
  change IsContour k hk γ at hγc
  change contourInt k hk γ = {1} at hInt
  change contourSupp γ = edgeBoundary k {1} at hsupp
  have hLHS : (boundaryPlusBalls k n (fun _ ↦ true) 1).card = 0 := by
    rw [boundaryPlusBalls_const_true k n le_rfl, Finset.card_empty]
  let g0 : CayleyGroup k := cayleyGen k 0
  have hgen_not1 : g0 ≠ 1 := cayleyGen_ne_one k 0
  have hmem_imp : unitBallEquiv hk g0 ∈ impPlusBalls k hk γ 1 := by
    rw [mem_impPlusBalls_iff]
    have hcnt : flippedNeighborCount k (contourSpinConfig k hk γ) g0 = 1 := by
      have hfilt : (directNeighbors k g0).filter
          (fun x ↦ contourSpinConfig k hk γ x ≠ contourSpinConfig k hk γ g0) = {1} := by
        ext x
        simp only [Finset.mem_filter, mem_directNeighbors_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hx1
          have hx_true : contourSpinConfig k hk γ x = true := by
            rw [contourSpinConfig_eq_true_iff, hInt, Finset.mem_singleton]; exact hx1
          have hg_true : contourSpinConfig k hk γ g0 = true := by
            rw [contourSpinConfig_eq_true_iff, hInt, Finset.mem_singleton]; exact hgen_not1
          simp [hx_true, hg_true] at hne
        · rintro rfl
          refine ⟨(cayleyTree_adj.mpr ⟨0, by simp [g0]⟩).symm, ?_⟩
          have h1f : contourSpinConfig k hk γ 1 = false := by
            rw [contourSpinConfig_eq_false_iff, hInt, Finset.mem_singleton]
          have hg_true : contourSpinConfig k hk γ g0 = true := by
            rw [contourSpinConfig_eq_true_iff, hInt, Finset.mem_singleton]; exact hgen_not1
          simp [h1f, hg_true]
      rw [flippedNeighborCount_def, hfilt, Finset.card_singleton]
    have hc_g0 : unitBallCenter (unitBallEquiv hk g0) = g0 := unitBallCenter_unitBall hk g0
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ballDomain_iff]
      refine ⟨1, Finset.mem_inter.mpr ⟨?_, mem_edgeFinsetVertices_iff.mpr
        ⟨s(1, g0), hsupp ▸ mem_edgeBoundary_mk_iff.mpr
          ⟨cayleyTree_adj.mpr ⟨0, by simp [g0]⟩,
            Or.inl ⟨Finset.mem_singleton_self _, Finset.notMem_singleton.mpr hgen_not1⟩⟩,
          Sym2.mem_mk_left _ _⟩⟩⟩
      rw [unitBallEquiv_coe]
      exact adj_mem_unitBall (cayleyTree_adj.mpr ⟨0, by simp [g0]⟩).symm
    · rw [hc_g0, contourSpinConfig_eq_true_iff, hInt, Finset.mem_singleton]
      exact hgen_not1
    · rwa [hc_g0]
  refine ⟨hγc, ?_⟩
  have hpos : 0 < (impPlusBalls k hk γ 1).card := Finset.card_pos.mpr ⟨_, hmem_imp⟩
  omega

/-- **Erratum 4a (`main.tex` lines 608–610)**: Lemma 6 quantifies over all $\sigma_n \in
\Omega_{V_n}$ rather than $\Omega_\gamma$; for $\sigma_n \equiv +1$ ($n = 2$) and
$\gamma = \{\partial_{\mathrm{edge}}(\{1\})\}$, $|\partial_1^+(\sigma_n)| = 0 \ne 3 =
|\partial_1^+(\chi_\gamma(\sigma_n))| + |\gamma_1^+|$. -/
theorem erratum_lemma6_outside_omega_counterexample :
    let γ : Finset (Finset (Sym2 (CayleyGroup 2))) := {edgeBoundary 2 {1}}
    IsContour 2 (by decide) γ ∧
      (boundaryPlusBalls 2 2 (fun _ ↦ true) 1).card ≠
        (boundaryPlusBalls 2 2 (contourErase 2 (by decide) γ (fun _ ↦ true)) 1).card +
          (impPlusBalls 2 (by decide) γ 1).card :=
  lemma6_outside_omega_general 2 2 (by decide)

private lemma lemma6_in_omega_general (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    let γ : Finset (Finset (Sym2 (CayleyGroup k))) := {edgeBoundary k (cayleyBall k n)}
    let σ : CayleyGroup k → Bool := contourToSpinConfig k hk {γ}
    (∀ x ∉ cayleyBall k n, σ x = true) ∧
      γ ∈ configContours k n σ ∧
      (boundaryMinusBalls k n (contourErase k hk γ σ) 0).card +
        (impMinusBalls k hk γ 0).card < (boundaryMinusBalls k n σ 0).card := by
  intro γ σ
  obtain ⟨hγc, hInt, hsupp⟩ := isContour_singleton_edgeBoundary hk
    ⟨1, one_mem_cayleyBall k n⟩ (treeInducedConnected_cayleyBall k n)
  change IsContour k hk γ at hγc
  change contourInt k hk γ = cayleyBall k n at hInt
  change contourSupp γ = edgeBoundary k (cayleyBall k n) at hsupp
  have hτ : IsContourConfig k n hk {γ} :=
    ⟨fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hγc,
     fun _ h ↦ (Finset.mem_singleton.mp h) ▸ (hsupp ▸ edgeBoundary_cayleyBall_vertices_subset),
     fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
       (Finset.mem_singleton.mp h2).symm) hne,
     fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
       (Finset.mem_singleton.mp h2).symm) hne⟩
  have hplus : ∀ x ∉ cayleyBall k n, σ x = true :=
    fun _ hx ↦ contourToSpinConfig_of_notMem_cayleyBall hτ hx
  have hγ_mem : γ ∈ configContours k n σ := by
    change γ ∈ configContours k n (contourToSpinConfig k hk {γ})
    rw [configContours_contourToSpinConfig hτ]
    exact Finset.mem_singleton_self _
  have hb1_mem : unitBallEquiv hk 1 ∈ boundaryMinusBalls k n σ 0 := by
    rw [mem_boundaryMinusBalls_iff]
    have hc1 : unitBallCenter (unitBallEquiv hk 1) = 1 := unitBallCenter_unitBall hk 1
    have h1_int : (1 : CayleyGroup k) ∈ contourInt k hk γ := by
      rw [hInt]; exact one_mem_cayleyBall k n
    have hσ1 : σ 1 = false :=
      contourToSpinConfig_eq_false_iff.mpr ⟨γ, Finset.mem_singleton_self _, h1_int⟩
    have hcnt0 : flippedNeighborCount k σ 1 = 0 := by
      rw [flippedNeighborCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [mem_directNeighbors_iff] at hx
      have hx_int : x ∈ contourInt k hk γ := by
        rw [hInt, mem_cayleyBall_iff]
        rcases cayleyTree_adj_wordLen_cases hx with h | h <;> rw [cayleyWordLen_one] at h <;> omega
      have hσx : σ x = false :=
        contourToSpinConfig_eq_false_iff.mpr ⟨γ, Finset.mem_singleton_self _, hx_int⟩
      simp [hσx, hσ1]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ballDomain_iff]
      exact ⟨1, Finset.mem_inter.mpr ⟨by rw [unitBallEquiv_coe]; exact self_mem_unitBall k 1,
        one_mem_cayleyBall k _⟩⟩
    · rwa [hc1]
    · rwa [hc1]
  have hb1_not_supp : unitBallEquiv hk 1 ∉
      ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
    rw [mem_ballDomain_iff]
    rintro ⟨x, hx⟩
    rw [Finset.mem_inter, unitBallEquiv_coe, mem_unitBall_iff, hsupp,
      mem_edgeFinsetVertices_iff] at hx
    obtain ⟨hx_len, e, he, hxe⟩ := hx
    obtain ⟨hadj, u, hu, v, hv, rfl⟩ := mem_edgeBoundary_iff.mp he
    rw [SimpleGraph.mem_edgeSet] at hadj
    rw [mem_cayleyBall_iff] at hu hv
    rw [← cayleyWordLen_eq_dist x] at hx_len
    have hlen_v : cayleyWordLen v = cayleyWordLen u + 1 := by
      rcases cayleyTree_adj_wordLen_cases hadj with h | h <;> omega
    have hx_ge : n ≤ cayleyWordLen x := by
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> omega
    omega
  have hb1_int : unitBallEquiv hk 1 ∈ interiorMinusZeroBalls k n hk γ σ := by
    rw [mem_interiorMinusZeroBalls_iff]
    refine ⟨hb1_mem, hb1_not_supp, ?_⟩
    rw [← unitBallEquiv_symm_apply hk, Equiv.symm_apply_apply, hInt]
    exact one_mem_cayleyBall k n
  have heq := card_boundaryMinusBalls_zero_eq_add_imp_add_interior hk hplus hγ_mem
  have hpos : 0 < (interiorMinusZeroBalls k n hk γ σ).card := Finset.card_pos.mpr ⟨_, hb1_int⟩
  exact ⟨hplus, hγ_mem, by omega⟩

/-- **Erratum 4b (`main.tex` lines 608–610)**: even for $\sigma_n \in \Omega_\gamma$, Lemma 6
fails at $i = 0$ for $\partial_0^-$: taking $n = 2$ and $\gamma = \{\partial_{\mathrm{edge}}
(V_2)\}$ with $\sigma_n = \sigma_\gamma \in \Omega_\gamma$, the root ball $b_1 \in
\partial_0^-(\sigma_n)$ lies strictly inside $V_2$ away from $V(\mathrm{supp}\,\gamma) = W_2 \cup
W_3$, so $|\partial_0^-(\sigma_n)| > |\partial_0^-(\chi_\gamma(\sigma_n))| + |\gamma_0^-|$. -/
theorem erratum_lemma6_in_omega_counterexample :
    let γ : Finset (Finset (Sym2 (CayleyGroup 2))) := {edgeBoundary 2 (cayleyBall 2 2)}
    let σ : CayleyGroup 2 → Bool := contourToSpinConfig 2 (by decide) {γ}
    (∀ x ∉ cayleyBall 2 2, σ x = true) ∧
      γ ∈ configContours 2 2 σ ∧
      (boundaryMinusBalls 2 2 (contourErase 2 (by decide) γ σ) 0).card +
        (impMinusBalls 2 (by decide) γ 0).card < (boundaryMinusBalls 2 2 σ 0).card :=
  lemma6_in_omega_general 2 2 (by decide) le_rfl

end GenuineCarrierErrata

end Papers.arxiv_2303_03045
