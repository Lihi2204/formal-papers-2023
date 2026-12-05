module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.Liouville
public import Mathlib.Data.List.TFAE

/-!
# The Dirichlet $L^1$-Liouville Property of Subgraphs

Formalizes the first part of Section 5 (*The Dirichlet $L^1$-Liouville property*,
`main.tex:560-663`) of Andrea Adriani and Alberto G. Setti, *The $L^1$-Liouville property on graphs*
(`arXiv:2305.01300v1`):

- Subgraph Dirichlet Green kernel `subgraphGreenKernel` and subgraph Dirichlet mean exit time
  `subgraphMeanExitTime` (Definition 5.2),
- Exhaustion convergence, minimality, Poisson equation, and global comparison
  (Remark 5.3),
- Equivalence between failure of the $\mathcal{D}$-$L^1$-Liouville property,
  $L^1(W, m)$-integrability of the Dirichlet Green kernel, and finiteness of the Dirichlet mean
  exit time (Theorem 5.4),
- Global $L^1$-Liouville criterion from a $\mathcal{D}$-$L^1$-Liouville subgraph or diverging
  subgraph mean exit times (Corollary 5.5).

Theorem 5.6 (cofinite subgraphs and graph ends) is formalized in
`Papers.arxiv_2305_01300.EndsCharacterization`.
-/

public section

open Filter WeightedGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2305_01300

/-! ### Private Helpers -/

private lemma formalLaplacian_eq_sum_toFinset {X : Type*} {b : X → X → ℝ}
    (hfin : IsLocallyFiniteWeight b) (f : X → ℝ) (x : X) :
    formalLaplacian b f x = ∑ y ∈ (hfin x).toFinset, b x y * (f x - f y) := by
  rw [formalLaplacian_def]
  exact tsum_eq_sum fun y hy ↦ by
    have h0 : b x y = 0 := by
      by_contra hne
      exact hy ((hfin x).mem_toFinset.mpr hne)
    simp [h0]

private lemma tsum_ofReal_ne_top_iff_summable {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x : X, ENNReal.ofReal (f x)) ≠ ⊤ ↔ Summable f := by
  constructor
  · intro hne
    exact (ENNReal.summable_toReal hne).congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  · intro hsumm
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm]
    exact ENNReal.ofReal_ne_top

private lemma exists_exiting_exhaustion_subset {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {U : Set X}
    (hU : Uᶜ.Nonempty ∨ Infinite X) :
    ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U ∧
      ∀ n, ExitsFinset b hb (S n) := by
  classical
  have hUc : U.Countable := (Set.countable_univ_iff.mpr
    (countable_of_connected_of_isLocallyFiniteWeight hb hfin hconn)).mono (Set.subset_univ U)
  have hEx : ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U := by
    by_cases hne : U.Nonempty
    · obtain ⟨f, hf⟩ := hUc.exists_eq_range hne
      refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun _ _ hmn ↦
        Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)), ?_⟩
      ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨_, k, _, hk⟩ ↦ hf ▸ hk ▸ Set.mem_range_self k, fun hx ↦ ?_⟩
      rw [hf] at hx; obtain ⟨k, rfl⟩ := hx; exact ⟨k, k, Nat.lt_succ_self k, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.refl _, by simp⟩
  obtain ⟨S, hmono, huniv⟩ := hEx
  refine ⟨S, hmono, huniv, fun n ↦ ?_⟩
  rcases hU with ⟨z, hz⟩ | hinf
  · exact ExitsFinset.of_connected_of_compl_nonempty hconn
      ⟨z, fun hm ↦ hz (huniv ▸ Set.mem_iUnion.mpr ⟨n, hm⟩)⟩
  · exact ExitsFinset.of_connected_of_infinite hconn (S n)

private lemma compl_subgraphInterior_nonempty {X : Type*} {b : X → X → ℝ}
    {W : Set X} (hW : W ≠ Set.univ) : (subgraphInterior b W)ᶜ.Nonempty := by
  obtain ⟨z₀, hz₀⟩ : (Wᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hW hempty
  exact ⟨z₀, fun h ↦ hz₀ (subgraphInterior_subset b W h)⟩

/-! ### Definition 5.2 and Remark 5.3: Subgraph Green Kernel and Mean Exit Time -/

section SubgraphGreenAndExitTime

variable {X : Type*} {b : X → X → ℝ}

/-- The Dirichlet Green kernel ${}^{\mathcal{D}}\!g_W(x, y)$ on a subgraph $W \subseteq X$,
defined as `dirichletGreenKernel b m (subgraphInterior b W) x y`. -/
@[expose] noncomputable def subgraphGreenKernel (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    (x y : X) : ℝ≥0∞ :=
  dirichletGreenKernel b m (subgraphInterior b W) x y

lemma subgraphGreenKernel_def (b : X → X → ℝ) (m : X → ℝ) (W : Set X) (x y : X) :
    subgraphGreenKernel b m W x y = dirichletGreenKernel b m (subgraphInterior b W) x y :=
  rfl

/-- The Dirichlet mean exit time ${}^{\mathcal{D}}\!E_W(x)$ on a subgraph $W \subseteq X$,
defined as `dirichletMeanExitTime b m (subgraphInterior b W) x`. -/
@[expose] noncomputable def subgraphMeanExitTime (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    (x : X) : ℝ≥0∞ :=
  dirichletMeanExitTime b m (subgraphInterior b W) x

lemma subgraphMeanExitTime_def (b : X → X → ℝ) (m : X → ℝ) (W : Set X) (x : X) :
    subgraphMeanExitTime b m W x = dirichletMeanExitTime b m (subgraphInterior b W) x :=
  rfl

@[simp, grind =]
lemma subgraphGreenKernel_of_notMem_left (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    {x : X} (hx : x ∉ subgraphInterior b W) (y : X) :
    subgraphGreenKernel b m W x y = 0 :=
  dirichletGreenKernel_of_notMem_left b m (subgraphInterior b W) hx y

@[simp, grind =]
lemma subgraphGreenKernel_of_notMem_right (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    (x : X) {y : X} (hy : y ∉ subgraphInterior b W) :
    subgraphGreenKernel b m W x y = 0 :=
  dirichletGreenKernel_of_notMem_right b m (subgraphInterior b W) x hy

@[simp, grind =]
lemma subgraphMeanExitTime_of_notMem (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    {x : X} (hx : x ∉ subgraphInterior b W) :
    subgraphMeanExitTime b m W x = 0 :=
  dirichletMeanExitTime_of_notMem b m (subgraphInterior b W) hx

lemma subgraphMeanExitTime_of_mem_boundary (b : X → X → ℝ) (m : X → ℝ) (W : Set X)
    {x : X} (hx : x ∈ subgraphBoundary b W) :
    subgraphMeanExitTime b m W x = 0 := by
  rw [subgraphBoundary_def, Set.mem_sdiff] at hx
  exact subgraphMeanExitTime_of_notMem b m W hx.2

theorem subgraphGreenKernel_symm (hb : IsGraphWeight b) (m : X → ℝ)
    (W : Set X) (x y : X) :
    subgraphGreenKernel b m W x y = subgraphGreenKernel b m W y x :=
  dirichletGreenKernel_symm hb m (subgraphInterior b W) x y

theorem subgraphGreenKernel_mono (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) (x y : X) :
    subgraphGreenKernel b m W₁ x y ≤ subgraphGreenKernel b m W₂ x y :=
  dirichletGreenKernel_mono hb hm (subgraphInterior_mono b hW) x y

theorem subgraphMeanExitTime_mono (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) (x : X) :
    subgraphMeanExitTime b m W₁ x ≤ subgraphMeanExitTime b m W₂ x :=
  dirichletMeanExitTime_mono hb hm (subgraphInterior_mono b hW) x

/-- Identity ${}^{\mathcal{D}}\!E_W(x) = \sum_{y \in W} {}^{\mathcal{D}}\!g_W(x, y) m(y)$. -/
theorem subgraphMeanExitTime_eq_tsum (b : X → X → ℝ) (m : X → ℝ) (W : Set X) (x : X) :
    subgraphMeanExitTime b m W x =
      ∑' y : W, subgraphGreenKernel b m W x y * ENNReal.ofReal (m y) := by
  rw [subgraphMeanExitTime_def, dirichletMeanExitTime_def]
  simp_rw [subgraphGreenKernel_def]
  symm
  refine tsum_subtype_eq_of_support_subset
    (f := fun y ↦ dirichletGreenKernel b m (subgraphInterior b W) x y * ENNReal.ofReal (m y))
    fun y hy ↦ ?_
  by_contra hyW
  have hyint : y ∉ subgraphInterior b W := fun h ↦ hyW (subgraphInterior_subset b W h)
  simp [dirichletGreenKernel_of_notMem_right b m (subgraphInterior b W) x hyint] at hy

/-- **Remark 5.3**: Exhaustion supremum identity for
${}^{\mathcal{D}}\!E_W$. -/
theorem subgraphMeanExitTime_eq_iSup_of_exhaustion (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) {W : Set X}
    {S : ℕ → Finset X} (hmono : Monotone S)
    (huniv : (⋃ n, (S n : Set X)) = subgraphInterior b W) (x : X) :
    subgraphMeanExitTime b m W x = ⨆ n, dirichletMeanExitTimeFin b m (S n) x :=
  dirichletMeanExitTime_eq_iSup_of_exhaustion hb hm hmono huniv x

/-- **Remark 5.3**: Exhaustion convergence ${}^{\mathcal{D}}\!E_r \to
{}^{\mathcal{D}}\!E_W$. -/
theorem tendsto_subgraphMeanExitTime_of_exhaustion (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) {W : Set X}
    {S : ℕ → Finset X} (hmono : Monotone S)
    (huniv : (⋃ n, (S n : Set X)) = subgraphInterior b W) (x : X) :
    Tendsto (fun n ↦ dirichletMeanExitTimeFin b m (S n) x) atTop
      (nhds (subgraphMeanExitTime b m W x)) :=
  tendsto_dirichletMeanExitTimeFin_of_exhaustion hb hm hmono huniv x

/-- **Remark 5.3**: Minimality of ${}^{\mathcal{D}}\!E_W$ among nonnegative
functions satisfying $\Delta u \ge 1$ on $\mathrm{int}\, W$. -/
theorem subgraphMeanExitTime_le_of_laplacian_ge (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : (subgraphInterior b W)ᶜ.Nonempty ∨ Infinite X)
    {u : X → ℝ} (hu0 : ∀ z, 0 ≤ u z)
    (hlap : ∀ z ∈ subgraphInterior b W, 1 ≤ weightedFormalLaplacian b m u z) (x : X) :
    subgraphMeanExitTime b m W x ≤ ENNReal.ofReal (u x) := by
  obtain ⟨S, hmono, huniv, hexit⟩ := exists_exiting_exhaustion_subset hb hfin hconn hW
  exact dirichletMeanExitTime_le_of_weightedFormalLaplacian_ge hb hfin hm hmono huniv hexit
    hu0 hlap x

/-- **Remark 5.3**: When ${}^{\mathcal{D}}\!E_W$ is finite on
$\mathrm{int}\, W$, its real value satisfies $\Delta {}^{\mathcal{D}}\!E_W = 1$ on
$\mathrm{int}\, W$ and ${}^{\mathcal{D}}\!E_W = 0$ on $\partial W$. -/
theorem laplacian_subgraphMeanExitTime_toReal (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : (subgraphInterior b W)ᶜ.Nonempty ∨ Infinite X)
    (hfinE : ∀ y ∈ subgraphInterior b W, subgraphMeanExitTime b m W y < ⊤) :
    (∀ x ∈ subgraphInterior b W,
      weightedFormalLaplacian b m (fun y ↦ (subgraphMeanExitTime b m W y).toReal) x = 1) ∧
    (∀ x ∈ subgraphBoundary b W,
      (subgraphMeanExitTime b m W x).toReal = 0) := by
  obtain ⟨S, hmono, huniv, hexit⟩ := exists_exiting_exhaustion_subset hb hfin hconn hW
  refine ⟨fun x hx ↦ weightedFormalLaplacian_dirichletMeanExitTime_toReal hb hfin hm hmono huniv
    hexit hx (hfinE x hx), fun x hx ↦ ?_⟩
  rw [subgraphMeanExitTime_of_mem_boundary b m W hx, ENNReal.toReal_zero]

/-- **Remark 5.3**: Global comparison ${}^{\mathcal{D}}\!E_W(x) \le E(x)$. -/
theorem subgraphMeanExitTime_le_meanExitTime (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) (W : Set X) (x : X) :
    subgraphMeanExitTime b m W x ≤ meanExitTime b m x :=
  dirichletMeanExitTime_le_meanExitTime hb hm (subgraphInterior b W) x

end SubgraphGreenAndExitTime

/-! ### Theorem 5.4: Characterization of the Dirichlet $L^1$-Liouville Property -/

section Theorem54

variable {X : Type*} {b : X → X → ℝ}

/-- Green's formula bound: for any finite $S \subseteq \mathrm{int}\, W$ with $x \in S$, if
$u \ge 0$ on $W$, then $\sum_{y \in S} g_S(x, y) L_b u(y) \le u(x)$. -/
private lemma sum_dirichletGreenKernelFinReal_mul_formalLaplacian_le
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : ∀ z, 0 < m z)
    {W : Set X} {S : Finset X} (hSW : (S : Set X) ⊆ subgraphInterior b W)
    (hexit : ExitsFinset b hb S) {x : X} (hxS : x ∈ S)
    {u : X → ℝ} (hu_nn : ∀ y ∈ W, 0 ≤ u y) :
    ∑ y ∈ S, dirichletGreenKernelFinReal b m S x y * formalLaplacian b u y ≤ u x := by
  classical
  let g := dirichletGreenKernelFinReal b m S x
  have hg_nn : ∀ y, 0 ≤ g y := dirichletGreenKernelFinReal_nonneg b m S x
  have hg_out : ∀ y, y ∉ S → g y = 0 := fun y hy ↦
    dirichletGreenKernelFinReal_of_notMem_right b m S x hy
  have hu_out : ∀ y ∈ S, ∀ z ∉ S, b y z ≠ 0 → 0 ≤ u z := by
    intro y hyS z _ hbyz
    have hyint := (mem_subgraphInterior_iff b W y).mp (hSW hyS)
    have hzW : z ∈ W := by
      by_contra hzW
      exact hbyz (by rw [hb.symm]; exact hyint.2 z hzW)
    exact hu_nn z hzW
  have hdiff : ∑ y ∈ S, (g y * formalLaplacian b u y - u y * formalLaplacian b g y) =
      - ∑ y ∈ S, ∑ z ∈ (hfin y).toFinset \ S, b y z * g y * u z := by
    have hexp : ∀ y ∈ S, g y * formalLaplacian b u y - u y * formalLaplacian b g y =
        (∑ z ∈ S, b y z * (g y * u y - g y * u z - (u y * g y - u y * g z))) +
        ∑ z ∈ (hfin y).toFinset \ S, b y z * (g y * (u y - u z) - u y * (g y - 0)) := by
      intro y _
      have hfu : formalLaplacian b u y =
          ∑ z ∈ (hfin y).toFinset ∪ S, b y z * (u y - u z) := by
        rw [formalLaplacian_def, tsum_eq_sum]
        intro z hz
        have h0 : b y z = 0 := by
          by_contra hne
          exact hz (Finset.mem_union_left S ((hfin y).mem_toFinset.mpr hne))
        simp [h0]
      have hfg : formalLaplacian b g y =
          ∑ z ∈ (hfin y).toFinset ∪ S, b y z * (g y - g z) := by
        rw [formalLaplacian_def, tsum_eq_sum]
        intro z hz
        have h0 : b y z = 0 := by
          by_contra hne
          exact hz (Finset.mem_union_left S ((hfin y).mem_toFinset.mpr hne))
        simp [h0]
      rw [hfu, hfg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hunion : (hfin y).toFinset ∪ S = S ∪ ((hfin y).toFinset \ S) := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint S ((hfin y).toFinset \ S) :=
        Finset.disjoint_left.mpr fun z hzS hzs ↦ (Finset.mem_sdiff.mp hzs).2 hzS
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun z _ ↦ by ring
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [hg_out z (Finset.mem_sdiff.mp hz).2]
        ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
    have hinner : ∑ y ∈ S, ∑ z ∈ S, b y z * (g y * u y - g y * u z - (u y * g y - u y * g z)) =
        0 := by
      have hswap : ∑ y ∈ S, ∑ z ∈ S, b y z * (u y * g z) =
          ∑ y ∈ S, ∑ z ∈ S, b y z * (g y * u z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hb.symm y z]; ring
      have hsplit : ∀ y ∈ S, ∑ z ∈ S, b y z * (g y * u y - g y * u z - (u y * g y - u y * g z)) =
          (∑ z ∈ S, b y z * (u y * g z)) - ∑ z ∈ S, b y z * (g y * u z) := fun y _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hswap, sub_self]
    rw [hinner, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hbd_nn : 0 ≤ ∑ y ∈ S, ∑ z ∈ (hfin y).toFinset \ S, b y z * g y * u z := by
    refine Finset.sum_nonneg fun y hyS ↦ Finset.sum_nonneg fun z hz ↦ ?_
    have hz' := Finset.mem_sdiff.mp hz
    have hbyz : b y z ≠ 0 := (hfin y).mem_toFinset.mp hz'.1
    exact mul_nonneg (mul_nonneg (hb.nonneg y z) (hg_nn y)) (hu_out y hyS z hz'.2 hbyz)
  have hfg_sum : ∑ y ∈ S, u y * formalLaplacian b g y = u x := by
    have hterm : ∀ y ∈ S, u y * formalLaplacian b g y = if x = y then u x else 0 := fun y hy ↦ by
      rw [formalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit hxS hy]
      split_ifs with hxy
      · subst hxy; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S x, ite_eq_left_iff.mpr fun h ↦ absurd hxS h]
  rw [Finset.sum_sub_distrib, hfg_sum] at hdiff
  linarith

/-- On a connected graph with $W \ne X$, the subgraph Dirichlet Green kernel ${}^{\mathcal{D}}\!g_W$
is finite everywhere: ${}^{\mathcal{D}}\!g_W(x, y) < \infty$ for all $x, y \in X$. -/
theorem subgraphGreenKernel_lt_top (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z)
    {W : Set X} (hW : W ≠ Set.univ) (x y : X) :
    subgraphGreenKernel b m W x y < ⊤ := by
  classical
  by_cases hxint : x ∈ subgraphInterior b W
  swap
  · rw [subgraphGreenKernel_of_notMem_left b m W hxint y]
    exact ENNReal.zero_lt_top
  by_cases hyint : y ∈ subgraphInterior b W
  swap
  · rw [subgraphGreenKernel_of_notMem_right b m W x hyint]
    exact ENNReal.zero_lt_top
  have hcompl_ne : (subgraphInterior b W)ᶜ.Nonempty := compl_subgraphInterior_nonempty hW
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion_subset hb hfin hconn (U := subgraphInterior b W) (Or.inl hcompl_ne)
  have hgw_lt : ∀ u w z₀ : X, u ∈ subgraphInterior b W → w ∈ subgraphInterior b W →
      z₀ ∉ subgraphInterior b W → 0 < b w z₀ → subgraphGreenKernel b m W u w < ⊤ := by
    intro u w z₀ hu hw hz₀ hbwz₀
    let f : X → ℝ := fun z ↦ if z ∈ subgraphInterior b W then 1 else 0
    have hf_nn : ∀ z ∈ W, 0 ≤ f z := fun z _ ↦ by dsimp [f]; split_ifs <;> norm_num
    have hfl_w : b w z₀ ≤ formalLaplacian b f w := by
      rw [formalLaplacian_eq_sum_toFinset hfin f w]
      have hz₀_mem : z₀ ∈ (hfin w).toFinset := (hfin w).mem_toFinset.mpr hbwz₀.ne'
      rw [← Finset.add_sum_erase _ _ hz₀_mem]
      have hterm : b w z₀ * (f w - f z₀) = b w z₀ := by
        dsimp [f]; simp [hw, hz₀]
      have hrest : 0 ≤ ∑ z ∈ (hfin w).toFinset.erase z₀, b w z * (f w - f z) := by
        refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (hb.nonneg w z) ?_
        dsimp [f]; simp only [hw, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    have hfl_nn : ∀ z ∈ subgraphInterior b W, 0 ≤ formalLaplacian b f z := by
      intro z hz
      rw [formalLaplacian_eq_sum_toFinset hfin f z]
      refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hb.nonneg z s) ?_
      dsimp [f]; simp only [hz, ↓reduceIte]; split_ifs <;> norm_num
    obtain ⟨Nu, hNu⟩ := Set.mem_iUnion.mp (huniv ▸ hu)
    obtain ⟨Nw, hNw⟩ := Set.mem_iUnion.mp (huniv ▸ hw)
    have hbound : ∀ n, dirichletGreenKernelFin b m (S n) u w ≤ ENNReal.ofReal (b w z₀)⁻¹ := by
      intro n
      let k := max n (max Nu Nw)
      have hSnSk : S n ⊆ S k := hmono (le_max_left n _)
      have huSk : u ∈ S k := hmono ((le_max_left Nu Nw).trans (le_max_right n _)) hNu
      have hwSk : w ∈ S k := hmono ((le_max_right Nu Nw).trans (le_max_right n _)) hNw
      have hSkW : (S k : Set X) ⊆ subgraphInterior b W := by
        rw [← huniv]; exact Set.subset_iUnion (fun j ↦ (S j : Set X)) k
      have hgreen := sum_dirichletGreenKernelFinReal_mul_formalLaplacian_le hb hfin hm hSkW
        (hexit k) huSk hf_nn
      have hsingle : dirichletGreenKernelFinReal b m (S k) u w * formalLaplacian b f w ≤
          ∑ z ∈ S k, dirichletGreenKernelFinReal b m (S k) u z * formalLaplacian b f z :=
        Finset.single_le_sum (fun z hz ↦ mul_nonneg
          (dirichletGreenKernelFinReal_nonneg b m (S k) u z) (hfl_nn z (hSkW hz))) hwSk
      have hfu_le : f u ≤ 1 := by
        have h1 : f u = 1 := by dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        linarith
      have hmul_le : dirichletGreenKernelFinReal b m (S k) u w * b w z₀ ≤ 1 := by
        have h1 : dirichletGreenKernelFinReal b m (S k) u w * b w z₀ ≤
            dirichletGreenKernelFinReal b m (S k) u w * formalLaplacian b f w :=
          mul_le_mul_of_nonneg_left hfl_w (dirichletGreenKernelFinReal_nonneg b m (S k) u w)
        linarith
      have hreal_le : dirichletGreenKernelFinReal b m (S k) u w ≤ (b w z₀)⁻¹ := by
        rw [inv_eq_one_div]
        exact (le_div_iff₀ hbwz₀).mpr hmul_le
      have hfin_le : dirichletGreenKernelFin b m (S n) u w ≤
          dirichletGreenKernelFin b m (S k) u w :=
        dirichletGreenKernelFin_mono hb hm hSnSk u w
      refine hfin_le.trans ?_
      rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit k) u w).ne,
        ← dirichletGreenKernelFinReal_def]
      exact ENNReal.ofReal_le_ofReal hreal_le
    rw [subgraphGreenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv]
    exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
  have hstep : ∀ u v z : X, u ∈ subgraphInterior b W → v ∈ subgraphInterior b W →
      z ∈ subgraphInterior b W → 0 < b v z →
      subgraphGreenKernel b m W u v < ⊤ → subgraphGreenKernel b m W u z < ⊤ := by
    intro u v z hu hv hz hbvz huv_lt
    obtain ⟨Nu, hNu⟩ := Set.mem_iUnion.mp (huniv ▸ hu)
    obtain ⟨Nv, hNv⟩ := Set.mem_iUnion.mp (huniv ▸ hv)
    obtain ⟨Nz, hNz⟩ := Set.mem_iUnion.mp (huniv ▸ hz)
    let M : ℝ := (weightedDegree b v * (subgraphGreenKernel b m W u v).toReal) / b v z
    have hbound : ∀ n, dirichletGreenKernelFin b m (S n) u z ≤ ENNReal.ofReal M := by
      intro n
      let k := max n (max Nu (max Nv Nz))
      have hSnSk : S n ⊆ S k := hmono (le_max_left n _)
      have huSk : u ∈ S k := hmono ((le_max_left Nu _).trans (le_max_right n _)) hNu
      have hvSk : v ∈ S k :=
        hmono (((le_max_left Nv Nz).trans (le_max_right Nu _)).trans (le_max_right n _)) hNv
      have hSkW : (S k : Set X) ⊆ subgraphInterior b W := by
        rw [← huniv]; exact Set.subset_iUnion (fun j ↦ (S j : Set X)) k
      let gs := dirichletGreenKernelFinReal b m (S k) u
      have hgs_nn : ∀ s, 0 ≤ gs s := dirichletGreenKernelFinReal_nonneg b m (S k) u
      have hfl : formalLaplacian b gs v = if u = v then 1 else 0 :=
        formalLaplacian_dirichletGreenKernelFinReal hb hfin hm (hexit k) huSk hvSk
      have hfl_nn : 0 ≤ formalLaplacian b gs v := by
        rw [hfl]; split_ifs <;> norm_num
      have hdeg : formalLaplacian b gs v =
          weightedDegree b v * gs v - ∑' s, b v s * gs s :=
        formalLaplacian_eq_deg_mul_sub hb (hfin.inFormalDomain gs) v
      have hsum_eq : ∑' s, b v s * gs s = ∑ s ∈ (hfin v).toFinset, b v s * gs s := by
        refine tsum_eq_sum fun s hs ↦ ?_
        have h0 : b v s = 0 := by
          by_contra hne
          exact hs ((hfin v).mem_toFinset.mpr hne)
        simp [h0]
      have hsingle : b v z * gs z ≤ ∑ s ∈ (hfin v).toFinset, b v s * gs s :=
        Finset.single_le_sum (fun s _ ↦ mul_nonneg (hb.nonneg v s) (hgs_nn s))
          ((hfin v).mem_toFinset.mpr hbvz.ne')
      have hgv_le : gs v ≤ (subgraphGreenKernel b m W u v).toReal := by
        dsimp [gs]
        rw [dirichletGreenKernelFinReal_def]
        exact ENNReal.toReal_mono huv_lt.ne
          (dirichletGreenKernelFin_le_dirichletGreenKernel hb hm hSkW u v)
      have hmul_le : gs z * b v z ≤
          weightedDegree b v * (subgraphGreenKernel b m W u v).toReal := by
        have h1 : gs v * weightedDegree b v ≤
            weightedDegree b v * (subgraphGreenKernel b m W u v).toReal := by
          rw [mul_comm (weightedDegree b v)]
          exact mul_le_mul_of_nonneg_right hgv_le (weightedDegree_nonneg hb v)
        linarith
      have hreal_le : gs z ≤ M := (le_div_iff₀ hbvz).mpr hmul_le
      refine (dirichletGreenKernelFin_mono hb hm hSnSk u z).trans ?_
      rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit k) u z).ne,
        ← dirichletGreenKernelFinReal_def]
      exact ENNReal.ofReal_le_ofReal hreal_le
    rw [subgraphGreenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv]
    exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
  obtain ⟨z₁, hz₁⟩ := hcompl_ne
  obtain ⟨p⟩ := hconn y z₁
  have hwalk : ∀ {a c : X}, (supportGraph b hb).Walk a c →
      a ∈ subgraphInterior b W → c ∉ subgraphInterior b W →
      subgraphGreenKernel b m W x a < ⊤ := by
    intro a c q
    induction q with
    | nil => intro ha hc; exact False.elim (hc ha)
    | @cons a u c hadj tail ih =>
      intro ha hc
      have hbau : 0 < b a u := (supportGraph_adj b hb a u).mp hadj
      by_cases hu : u ∈ subgraphInterior b W
      · exact hstep x u a hxint hu ha (by rw [hb.symm]; exact hbau) (ih hu hc)
      · exact hgw_lt x a u hxint ha hu hbau
  exact hwalk p hyint hz₁

/-- On a connected graph with $W \ne X$ and $x \in \mathrm{int}\, W$,
${}^{\mathcal{D}}\!g_W(x, x) > 0$. -/
theorem subgraphGreenKernel_self_pos (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z)
    {W : Set X} (hW : W ≠ Set.univ) {x : X} (hx : x ∈ subgraphInterior b W) :
    0 < subgraphGreenKernel b m W x x := by
  have hexit : ExitsFinset b hb {x} := by
    obtain ⟨z₀, hz₀⟩ : (Wᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      exact hW hempty
    exact ExitsFinset.of_connected_of_compl_nonempty hconn
      ⟨z₀, fun hmem ↦ hz₀ (by
        rw [Finset.mem_singleton] at hmem
        subst hmem
        exact subgraphInterior_subset b W hx)⟩
  have hpos_real : 0 < dirichletGreenKernelFinReal b m {x} x x :=
    dirichletGreenKernelFinReal_self_pos hb hfin hm hexit (Finset.mem_singleton_self x)
  have hpos_enn : 0 < dirichletGreenKernelFin b m {x} x x := by
    rw [dirichletGreenKernelFinReal_def] at hpos_real
    exact ENNReal.toReal_pos_iff.mp hpos_real |>.1
  exact lt_of_lt_of_le hpos_enn
    (dirichletGreenKernelFin_le_dirichletGreenKernel hb hm (by simpa using hx) x x)

/-- Domain Poisson equation for ${}^{\mathcal{D}}\!g_W$: when $W \ne X$ and
$x \in \mathrm{int}\, W$, $\Delta ({}^{\mathcal{D}}\!g_W(x, \cdot).\mathrm{toReal})(y) =
m(x)^{-1} \mathbf{1}_{x = y}$ for all $y \in \mathrm{int}\, W$. -/
theorem laplacian_subgraphGreenKernel_toReal [DecidableEq X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : W ≠ Set.univ) {x y : X}
    (hx : x ∈ subgraphInterior b W) (hy : y ∈ subgraphInterior b W) :
    weightedFormalLaplacian b m (fun z ↦ (subgraphGreenKernel b m W x z).toReal) y =
      if x = y then (m x)⁻¹ else 0 := by
  have hcompl_ne : (subgraphInterior b W)ᶜ.Nonempty := compl_subgraphInterior_nonempty hW
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion_subset hb hfin hconn (U := subgraphInterior b W) (Or.inl hcompl_ne)
  exact weightedFormalLaplacian_dirichletGreenKernel_toReal hb hfin hm hmono huniv hexit hx hy
    fun z ↦ subgraphGreenKernel_lt_top hb hfin hconn hm hW x z

/-- Positivity of ${}^{\mathcal{D}}\!g_W$ along connected interior components. -/
theorem subgraphGreenKernel_pos_of_reachable (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z)
    {W : Set X} (hW : W ≠ Set.univ) {x y : X}
    (hx : x ∈ subgraphInterior b W) (hy : y ∈ subgraphInterior b W)
    (hreach : ((supportGraph b hb).induce (subgraphInterior b W)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    0 < subgraphGreenKernel b m W x y := by
  classical
  let u : X → ℝ := fun z ↦ (subgraphGreenKernel b m W x z).toReal
  have hux : 0 < u x := ENNReal.toReal_pos
    (subgraphGreenKernel_self_pos hb hfin hconn hm hW hx).ne'
    (subgraphGreenKernel_lt_top hb hfin hconn hm hW x x).ne
  have hstep : ∀ {a c : X}, a ∈ subgraphInterior b W → c ∈ subgraphInterior b W →
      (supportGraph b hb).Adj a c → 0 < u a → 0 < u c := by
    intro a c ha hc hadj hua
    have hlap : 0 ≤ weightedFormalLaplacian b m u c := by
      rw [laplacian_subgraphGreenKernel_toReal hb hfin hconn hm hW hx hc]
      split_ifs
      · exact inv_nonneg.mpr (hm x).le
      · exact le_rfl
    have hfl : 0 ≤ formalLaplacian b u c := by
      have h := mul_nonneg (hm c).le hlap
      rwa [mul_weightedFormalLaplacian_eq_formalLaplacian b u (hm c)] at h
    by_contra hle
    have huc : u c = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    have hbac : 0 < b c a := (supportGraph_adj b hb c a).mp hadj.symm
    rw [formalLaplacian_eq_sum_toFinset hfin u c] at hfl
    have ha_mem : a ∈ (hfin c).toFinset := (hfin c).mem_toFinset.mpr hbac.ne'
    rw [← Finset.add_sum_erase _ _ ha_mem] at hfl
    have hterm : b c a * (u c - u a) < 0 := by
      rw [huc, zero_sub, mul_neg]
      exact neg_lt_zero.mpr (mul_pos hbac hua)
    have hrest : ∑ z ∈ (hfin c).toFinset.erase a, b c z * (u c - u z) ≤ 0 := by
      refine Finset.sum_nonpos fun z _ ↦ ?_
      rw [huc, zero_sub, mul_neg]
      exact neg_nonpos.mpr (mul_nonneg (hb.nonneg c z) ENNReal.toReal_nonneg)
    linarith
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a c : subgraphInterior b W},
      ((supportGraph b hb).induce (subgraphInterior b W)).Walk a c → 0 < u a.1 → 0 < u c.1 := by
    intro a c q
    induction q with
    | nil => exact id
    | @cons v w z hadj tail ih =>
      intro hv
      exact ih (hstep v.2 w.2 hadj hv)
  have huy : 0 < u y := hwalk p hux
  exact (ENNReal.toReal_pos_iff.mp huy).1

/-- Key comparison lemma on any subgraph $W \ne X$: if $u \ge 0$ on $W$, $\Delta u \ge 0$ on
$\mathrm{int}\, W$, $u = 0$ on $\partial W$, and $u(x_0) > 0$ at some $x_0 \in \mathrm{int}\, W$,
then there exists $\alpha > 0$ such that $\alpha \cdot {}^{\mathcal{D}}\!g_W(x_0, y) \le u(y)$
for all $y \in W$. -/
private lemma exists_mul_subgraphGreenKernel_le (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : W ≠ Set.univ) {u : X → ℝ}
    (hu_nn : ∀ y ∈ W, 0 ≤ u y)
    (hlap : ∀ y ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u y)
    {x₀ : X} (hx₀ : x₀ ∈ subgraphInterior b W) (hpos : 0 < u x₀) :
    ∃ α : ℝ, 0 < α ∧ ∀ y : X,
      ENNReal.ofReal α * subgraphGreenKernel b m W x₀ y ≤ ENNReal.ofReal (max (u y) 0) := by
  classical
  let α : ℝ := u x₀ / ((subgraphGreenKernel b m W x₀ x₀).toReal + 1)
  have hgx₀_lt : subgraphGreenKernel b m W x₀ x₀ < ⊤ :=
    subgraphGreenKernel_lt_top hb hfin hconn hm hW x₀ x₀
  have hden_pos : 0 < (subgraphGreenKernel b m W x₀ x₀).toReal + 1 := by
    linarith [ENNReal.toReal_nonneg (a := subgraphGreenKernel b m W x₀ x₀)]
  have hα_pos : 0 < α := div_pos hpos hden_pos
  have hcompl_ne : (subgraphInterior b W)ᶜ.Nonempty := compl_subgraphInterior_nonempty hW
  obtain ⟨S, hmono, huniv, hexit⟩ :=
    exists_exiting_exhaustion_subset hb hfin hconn (U := subgraphInterior b W) (Or.inl hcompl_ne)
  obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp (huniv ▸ hx₀)
  refine ⟨α, hα_pos, fun y ↦ ?_⟩
  by_cases hyint : y ∈ subgraphInterior b W
  swap
  · rw [subgraphGreenKernel_of_notMem_right b m W x₀ hyint, mul_zero]
    exact zero_le
  obtain ⟨Ny, hNy⟩ := Set.mem_iUnion.mp (huniv ▸ hyint)
  have hbound : ∀ n, dirichletGreenKernelFin b m (S n) x₀ y ≤
      ENNReal.ofReal (u y / α) := by
    intro n
    let k := max n (max N₀ Ny)
    have hSnSk : S n ⊆ S k := hmono (le_max_left n _)
    have hx₀Sk : x₀ ∈ S k := hmono ((le_max_left N₀ Ny).trans (le_max_right n _)) hN₀
    have hySk : y ∈ S k := hmono ((le_max_right N₀ Ny).trans (le_max_right n _)) hNy
    have hSkW : (S k : Set X) ⊆ subgraphInterior b W := by
      rw [← huniv]; exact Set.subset_iUnion (fun j ↦ (S j : Set X)) k
    let S' := (S k).erase x₀
    have hS'sub : (S' : Set X) ⊆ S k := fun _ hz ↦ Finset.mem_of_mem_erase hz
    have hexit' : ExitsFinset b hb S' := by
      rcases hcompl_ne with ⟨z₀, hz₀⟩
      exact ExitsFinset.of_connected_of_compl_nonempty hconn
        ⟨z₀, fun h ↦ hz₀ (hSkW (hS'sub h))⟩
    have hgx₀_le : dirichletGreenKernelFinReal b m (S k) x₀ x₀ ≤
        (subgraphGreenKernel b m W x₀ x₀).toReal := by
      rw [dirichletGreenKernelFinReal_def]
      exact ENNReal.toReal_mono hgx₀_lt.ne
        (dirichletGreenKernelFin_le_dirichletGreenKernel hb hm hSkW x₀ x₀)
    have hαg_le : α * dirichletGreenKernelFinReal b m (S k) x₀ x₀ ≤ u x₀ := by
      have h1 : dirichletGreenKernelFinReal b m (S k) x₀ x₀ ≤
          (subgraphGreenKernel b m W x₀ x₀).toReal + 1 := by linarith
      calc α * dirichletGreenKernelFinReal b m (S k) x₀ x₀
          ≤ α * ((subgraphGreenKernel b m W x₀ x₀).toReal + 1) :=
            mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ = u x₀ := div_mul_cancel₀ _ hden_pos.ne'
    let v : X → ℝ := fun z ↦ u z - α * dirichletGreenKernelFinReal b m (S k) x₀ z
    have hv_lap : ∀ z ∈ S', 0 ≤ weightedFormalLaplacian b m v z := by
      intro z hz
      have hzSk : z ∈ S k := Finset.mem_of_mem_erase hz
      have hzx₀ : x₀ ≠ z := (Finset.ne_of_mem_erase hz).symm
      have hv_eq : v = u - α • dirichletGreenKernelFinReal b m (S k) x₀ := rfl
      rw [hv_eq, weightedFormalLaplacian_sub hb m (hfin.inFormalDomain u) (hfin.inFormalDomain _),
        weightedFormalLaplacian_smul,
        weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm (hexit k) hx₀Sk hzSk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hzx₀, mul_zero, sub_zero]
      exact hlap z (hSkW hzSk)
    have hv_out : ∀ z ∈ S', ∀ w ∉ S', b z w ≠ 0 → 0 ≤ v w := by
      intro z hz w hw hbw
      have hzSk : z ∈ S k := Finset.mem_of_mem_erase hz
      have hzint := (mem_subgraphInterior_iff b W z).mp (hSkW hzSk)
      have hwW : w ∈ W := by
        by_contra hwW
        exact hbw (by rw [hb.symm]; exact hzint.2 w hwW)
      by_cases hwx₀ : w = x₀
      · subst hwx₀
        dsimp [v]
        linarith
      · have hwSk : w ∉ S k := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwx₀, h⟩)
        dsimp [v]
        rw [dirichletGreenKernelFinReal_of_notMem_right b m (S k) x₀ hwSk, mul_zero, sub_zero]
        exact hu_nn w hwW
    have hv_y : 0 ≤ v y := by
      by_cases hyx₀ : y = x₀
      · subst hyx₀; dsimp [v]; linarith
      · exact nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit' hv_lap hv_out y
          (Finset.mem_erase.mpr ⟨hyx₀, hySk⟩)
    have hreal_le : dirichletGreenKernelFinReal b m (S k) x₀ y ≤ u y / α := by
      rw [le_div_iff₀ hα_pos]
      dsimp [v] at hv_y
      linarith
    refine (dirichletGreenKernelFin_mono hb hm hSnSk x₀ y).trans ?_
    rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit k) x₀ y).ne,
      ← dirichletGreenKernelFinReal_def]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsup : subgraphGreenKernel b m W x₀ y ≤ ENNReal.ofReal (u y / α) := by
    rw [subgraphGreenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv]
    exact iSup_le hbound
  have huy_nn : 0 ≤ u y := hu_nn y (subgraphInterior_subset b W hyint)
  rw [max_eq_left huy_nn]
  calc ENNReal.ofReal α * subgraphGreenKernel b m W x₀ y
      ≤ ENNReal.ofReal α * ENNReal.ofReal (u y / α) := by gcongr
    _ = ENNReal.ofReal (α * (u y / α)) := (ENNReal.ofReal_mul hα_pos.le).symm
    _ = ENNReal.ofReal (u y) := by rw [mul_div_cancel₀ _ hα_pos.ne']

/-- **Theorem 5.4** (general existential characterization, `main.tex:616-653`):
On a connected locally finite weighted graph with $W \ne X$, $W$ fails to be
$\mathcal{D}$-$L^1$-Liouville if and only if there exists $x \in \mathrm{int}\, W$ with
${}^{\mathcal{D}}\!E_W(x) < \infty$ (equivalently, ${}^{\mathcal{D}}\!g_W(x, \cdot) \in L^1(W, m)$
for some $x \in \mathrm{int}\, W$). Note: this holds without assuming connectedness of
$\mathrm{int}\, W$. -/
theorem not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : W ≠ Set.univ) :
    ¬ IsDirichletL1Liouville b m W ↔
      ∃ x ∈ subgraphInterior b W, subgraphMeanExitTime b m W x < ⊤ := by
  classical
  constructor
  · intro hnot
    rw [isDirichletL1Liouville_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu_nn, hlap, hbdry, hsum, x₀, hx₀W, hux₀_ne⟩ := hnot
    have hx₀int : x₀ ∈ subgraphInterior b W := by
      by_contra hnotint
      exact hux₀_ne (hbdry x₀ (by rw [subgraphBoundary_def, Set.mem_sdiff]; exact ⟨hx₀W, hnotint⟩))
    have hux₀_pos : 0 < u x₀ := lt_of_le_of_ne (hu_nn x₀ hx₀W) (Ne.symm hux₀_ne)
    obtain ⟨α, hα_pos, hle⟩ := exists_mul_subgraphGreenKernel_le hb hfin hconn hm hW
      hu_nn hlap hx₀int hux₀_pos
    have hsum_enn : (∑' y : W, ENNReal.ofReal (u y.1 * m y.1)) ≠ ⊤ :=
      (tsum_ofReal_ne_top_iff_summable fun y : W ↦
        mul_nonneg (hu_nn y.1 y.2) (hm y.1).le).mpr hsum
    have hEW_le : ENNReal.ofReal α * subgraphMeanExitTime b m W x₀ ≤
        ∑' y : W, ENNReal.ofReal (u y.1 * m y.1) := by
      rw [subgraphMeanExitTime_eq_tsum, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y : W ↦ ?_
      have hmax : max (u y.1) 0 = u y.1 := max_eq_left (hu_nn y.1 y.2)
      have hy := hle y.1
      rw [hmax] at hy
      rw [← mul_assoc, ENNReal.ofReal_mul (hu_nn y.1 y.2)]
      gcongr
    refine ⟨x₀, hx₀int, ?_⟩
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα_pos).ne'] at hEW_le
    exact hsum_enn (top_le_iff.mp hEW_le)
  · rintro ⟨x₀, hx₀int, hlt⟩
    rw [isDirichletL1Liouville_iff]
    push Not
    let u : X → ℝ := fun y ↦ (subgraphGreenKernel b m W x₀ y).toReal
    have hu_nn : ∀ y ∈ W, 0 ≤ u y := fun _ _ ↦ ENNReal.toReal_nonneg
    have hu_lap : ∀ y ∈ subgraphInterior b W, 0 ≤ weightedFormalLaplacian b m u y := by
      intro y hy
      rw [laplacian_subgraphGreenKernel_toReal hb hfin hconn hm hW hx₀int hy]
      split_ifs
      · exact inv_nonneg.mpr (hm x₀).le
      · exact le_rfl
    have hu_bdry : ∀ y ∈ subgraphBoundary b W, u y = 0 := by
      intro y hy
      rw [subgraphBoundary_def, Set.mem_sdiff] at hy
      dsimp [u]
      rw [subgraphGreenKernel_of_notMem_right b m W x₀ hy.2, ENNReal.toReal_zero]
    have hu_sum : Summable (fun y : W ↦ u y.1 * m y.1) := by
      rw [← tsum_ofReal_ne_top_iff_summable fun y : W ↦
        mul_nonneg (hu_nn y.1 y.2) (hm y.1).le]
      have heq : (∑' y : W, ENNReal.ofReal (u y.1 * m y.1)) =
          subgraphMeanExitTime b m W x₀ := by
        rw [subgraphMeanExitTime_eq_tsum]
        refine tsum_congr fun y : W ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (subgraphGreenKernel_lt_top hb hfin hconn hm hW x₀ y.1).ne]
      rw [heq]
      exact hlt.ne
    have hux₀_pos : 0 < u x₀ := ENNReal.toReal_pos
      (subgraphGreenKernel_self_pos hb hfin hconn hm hW hx₀int).ne'
      (subgraphGreenKernel_lt_top hb hfin hconn hm hW x₀ x₀).ne
    exact ⟨u, hu_nn, hu_lap, hu_bdry, hu_sum, x₀, subgraphInterior_subset b W hx₀int,
      hux₀_pos.ne'⟩

/-- Equivalence between finite Dirichlet mean exit time ${}^{\mathcal{D}}\!E_W(x) < \infty$ and
real $L^1(W, m)$-integrability of ${}^{\mathcal{D}}\!g_W(x, \cdot)$ when $W \ne X$. -/
theorem subgraphMeanExitTime_lt_top_iff_summable (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : W ≠ Set.univ) (x : X) :
    subgraphMeanExitTime b m W x < ⊤ ↔
      Summable (fun y : W ↦ (subgraphGreenKernel b m W x y).toReal * m y) := by
  have hnn : ∀ y : W, 0 ≤ (subgraphGreenKernel b m W x y.1).toReal * m y.1 :=
    fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hm y.1).le
  rw [lt_top_iff_ne_top, ← tsum_ofReal_ne_top_iff_summable hnn]
  have heq : (∑' y : W, ENNReal.ofReal ((subgraphGreenKernel b m W x y.1).toReal * m y.1)) =
      subgraphMeanExitTime b m W x := by
    rw [subgraphMeanExitTime_eq_tsum]
    refine tsum_congr fun y : W ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (subgraphGreenKernel_lt_top hb hfin hconn hm hW x y.1).ne]
  rw [heq]

/-- **Theorem 5.4** (connected-interior universal form, `main.tex:616-626`):
For a connected-interior subgraph $W \ne X$, the following are equivalent (`List.TFAE`):
1. $W$ is not $\mathcal{D}$-$L^1$-Liouville;
2. ${}^{\mathcal{D}}\!g_W(x, \cdot) \in L^1(W, m)$ for every $x \in W$;
3. ${}^{\mathcal{D}}\!E_W(x) < \infty$ for every $x \in W$ (and
   ${}^{\mathcal{D}}\!E_W(x) = \sum_{y \in W} {}^{\mathcal{D}}\!g_W(x, y) m(y)$). -/
theorem tfae_not_isDirichletL1Liouville_of_connected (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hW : W ≠ Set.univ)
    (hWne : (subgraphInterior b W).Nonempty)
    (hWconn : ((supportGraph b hb).induce (subgraphInterior b W)).Connected) :
    List.TFAE [
      ¬ IsDirichletL1Liouville b m W,
      ∀ x ∈ W, Summable (fun y : W ↦ (subgraphGreenKernel b m W x y).toReal * m y),
      ∀ x ∈ W, subgraphMeanExitTime b m W x < ⊤ ∧
        subgraphMeanExitTime b m W x =
          ∑' y : W, subgraphGreenKernel b m W x y * ENNReal.ofReal (m y)
    ] := by
  have hcompl_ne : (subgraphInterior b W)ᶜ.Nonempty := compl_subgraphInterior_nonempty hW
  tfae_have 1 → 3 := by
    intro hnot x _
    obtain ⟨x₀, hx₀int, hx₀lt⟩ :=
      (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top hb hfin hconn hm hW).mp
        hnot
    refine ⟨?_, subgraphMeanExitTime_eq_tsum b m W x⟩
    by_cases hxint : x ∈ subgraphInterior b W
    · exact forall_dirichletMeanExitTime_lt_top_of_exists hb hfin hm hconn hWconn
        (Or.inl hcompl_ne) ⟨x₀, hx₀int, hx₀lt⟩ x hxint
    · rw [subgraphMeanExitTime_of_notMem b m W hxint]
      exact ENNReal.zero_lt_top
  tfae_have 3 → 2 := by
    intro h3 x hxW
    exact (subgraphMeanExitTime_lt_top_iff_summable hb hfin hconn hm hW x).mp (h3 x hxW).1
  tfae_have 2 → 1 := by
    intro h2
    obtain ⟨x₀, hx₀int⟩ := hWne
    have hlt := (subgraphMeanExitTime_lt_top_iff_summable hb hfin hconn hm hW x₀).mpr
      (h2 x₀ (subgraphInterior_subset b W hx₀int))
    exact (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top
      hb hfin hconn hm hW).mpr ⟨x₀, hx₀int, hlt⟩
  tfae_finish

end Theorem54

/-! ### Corollary 5.5: Global $L^1$-Liouville Property from Subgraphs -/

section Corollary55

variable {X : Type*} {b : X → X → ℝ}

/-- **Corollary 5.5 (Part 1, `main.tex:657-659`)**: If a subgraph $W$ with nonempty interior is
$\mathcal{D}$-$L^1$-Liouville, then the whole graph $G$ is $L^1$-Liouville. -/
theorem isL1Liouville_of_isDirichletL1Liouville (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) {W : Set X} (hWne : (subgraphInterior b W).Nonempty)
    (hDL : IsDirichletL1Liouville b m W) :
    IsL1Liouville b m := by
  by_cases hW : W = Set.univ
  · subst hW
    rw [isL1Liouville_iff]
    intro u hu_nn hlap hsum x y
    rw [isDirichletL1Liouville_iff] at hDL
    have hsub : Summable (fun z : (Set.univ : Set X) ↦ u z.1 * m z.1) :=
      (Equiv.Set.univ X).summable_iff.mpr hsum
    have hzero : ∀ z ∈ (Set.univ : Set X), u z = 0 :=
      hDL u (fun z _ ↦ hu_nn z) (fun z _ ↦ hlap z)
        (fun z hz ↦ by
          rw [subgraphBoundary_def, subgraphInterior_univ, Set.sdiff_self] at hz
          exact False.elim hz) hsub
    rw [hzero x (Set.mem_univ x), hzero y (Set.mem_univ y)]
  · obtain ⟨x₀, hx₀int⟩ := hWne
    have hEW_top : subgraphMeanExitTime b m W x₀ = ⊤ := by
      by_contra hne
      exact (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top
        hb hfin hconn hm hW).mpr ⟨x₀, hx₀int, lt_top_iff_ne_top.mpr hne⟩ hDL
    have hE_top : meanExitTime b m x₀ = ⊤ :=
      top_le_iff.mp (hEW_top ▸ subgraphMeanExitTime_le_meanExitTime hb hm W x₀)
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mpr hE_top

/-- **Corollary 5.5 (Part 2, `main.tex:658-659`)**: If there exists a sequence of subgraphs
$W_k$ and a vertex $x_0$ such that ${}^{\mathcal{D}}\!E_{W_k}(x_0) \to \infty$, then $G$ is
$L^1$-Liouville. -/
theorem isL1Liouville_of_tendsto_subgraphMeanExitTime_top (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (W : ℕ → Set X) (x₀ : X)
    (htend : Tendsto (fun k ↦ subgraphMeanExitTime b m (W k) x₀) atTop (𝓝 ⊤)) :
    IsL1Liouville b m := by
  have hle : ∀ k : ℕ, subgraphMeanExitTime b m (W k) x₀ ≤ meanExitTime b m x₀ :=
    fun k ↦ subgraphMeanExitTime_le_meanExitTime hb hm (W k) x₀
  have hE_top : meanExitTime b m x₀ = ⊤ :=
    top_le_iff.mp (le_of_tendsto htend (Eventually.of_forall hle))
  exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mpr hE_top

end Corollary55


end Papers.arxiv_2305_01300
