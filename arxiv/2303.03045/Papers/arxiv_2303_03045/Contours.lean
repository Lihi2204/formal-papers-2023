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

public import Papers.arxiv_2303_03045.Subcontours

/-!
# Contour Configurations, Spin–Contour Bijection, and Unit-Ball Tree Isomorphism

Formalization of the remaining contour geometry from Section 5 of Rahmatullaev, Rasulova, and
Asqarov (`arXiv:2303.03045v1`, lines 565–579 and 599–606): valid contour configurations
`IsContourConfig`, the two-way spin–contour bijection `spinToContourConfigEquiv` between
$+1$-boundary configurations on $V_n$ and contour configurations, intrinsic improper ball counts
$\mathrm{imp}_i^\varepsilon \gamma$ and $|\gamma|$, contour-erasure maps $\chi_\gamma$, and the
graph isomorphism $G(M) \simeq \Gamma^k$ on unit balls.

## Main declarations

* `Papers.arxiv_2303_03045.IsContourConfig`,
  `Papers.arxiv_2303_03045.IsContour.contourInt_subset_cayleyBall`,
  `Papers.arxiv_2303_03045.dist_ge_three_of_disjoint_contourInt`,
  `Papers.arxiv_2303_03045.configContours_isContourConfig`.
* `Papers.arxiv_2303_03045.contourToSpinConfig`,
  `Papers.arxiv_2303_03045.contourToSpinConfig_of_notMem_cayleyBall`,
  `Papers.arxiv_2303_03045.contourToSpinConfig_configContours`,
  `Papers.arxiv_2303_03045.configContours_contourToSpinConfig`,
  `Papers.arxiv_2303_03045.spinToContourConfigEquiv`.
* `Papers.arxiv_2303_03045.contourSpinConfig`, `Papers.arxiv_2303_03045.impPlusBalls`,
  `Papers.arxiv_2303_03045.impMinusBalls`, `Papers.arxiv_2303_03045.impBalls`,
  `Papers.arxiv_2303_03045.contourLen`, `Papers.arxiv_2303_03045.contourErase`,
  `Papers.arxiv_2303_03045.eq_contourSpinConfig_on_ballDomain_supp`,
  `Papers.arxiv_2303_03045.impPlusBalls_eq_filter_boundaryPlusBalls`,
  `Papers.arxiv_2303_03045.impMinusBalls_eq_filter_boundaryMinusBalls`,
  `Papers.arxiv_2303_03045.configContours_contourErase`.
* `Papers.arxiv_2303_03045.unitBallEdges`, `Papers.arxiv_2303_03045.unitBallGraph`,
  `Papers.arxiv_2303_03045.unitBallGraph_adj_iff`, `Papers.arxiv_2303_03045.unitBallGraphIso`,
  `Papers.arxiv_2303_03045.isTree_unitBallGraph`,
  `Papers.arxiv_2303_03045.isRegularOfDegree_unitBallGraph`.

## Source correspondence

Corresponds to Section 5 (contours, spin–contour bijection, $\chi_\gamma$, and $G(M)$) of
`arXiv:2303.03045v1`:
* Properties (i)–(ii) and $\sigma_n \leftrightarrow \tau(\sigma_n)$ (lines 571–576):
  `IsContourConfig`, `contourToSpinConfig`, `spinToContourConfigEquiv`.
* Improper ball sets $\mathrm{imp}_i^\varepsilon \gamma$, $\mathrm{imp}\,\gamma$, $|\gamma|$
  (lines 565–568): `impPlusBalls`, `impMinusBalls`, `impBalls`, `contourLen`.
* Erasure map $\chi_\gamma$ (lines 599–605): `contourErase`, `configContours_contourErase`.
* Unit-ball graph $G(M) \simeq \Gamma^k$ (lines 577–578): `unitBallGraph`, `unitBallGraphIso`,
  `isTree_unitBallGraph`, `isRegularOfDegree_unitBallGraph`.

## Formalization Notes

* Lines 571–576 omit disjointness of contour interiors in (i)–(ii); `IsContourConfig` enforces
  `Disjoint (contourInt k hk γ₁) (contourInt k hk γ₂)`, which holds automatically for every
  `configContours k n σ` and makes `spinToContourConfigEquiv` a true bijection.
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section ContourBijection

/-- Valid contour configuration $\tau$ in volume $V_n$ (properties (i)–(ii) together with pairwise
disjoint interiors). -/
def IsContourConfig (k n : ℕ) (hk : 1 ≤ k)
    (τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))) : Prop :=
  (∀ γ ∈ τ, IsContour k hk γ) ∧
    (∀ γ ∈ τ, edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1)) ∧
    (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ → 2 < edgeSetDist k (contourSupp γ₁) (contourSupp γ₂)) ∧
    (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ → Disjoint (contourInt k hk γ₁) (contourInt k hk γ₂))

/-- Definitional unfolding of `IsContourConfig`. -/
theorem isContourConfig_def (k n : ℕ) (hk : 1 ≤ k)
    (τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))) :
    IsContourConfig k n hk τ =
      ((∀ γ ∈ τ, IsContour k hk γ) ∧
        (∀ γ ∈ τ, edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1)) ∧
        (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ →
          2 < edgeSetDist k (contourSupp γ₁) (contourSupp γ₂)) ∧
        (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ →
          Disjoint (contourInt k hk γ₁) (contourInt k hk γ₂))) := rfl

@[simp, grind =] theorem isContourConfig_iff {k n : ℕ} {hk : 1 ≤ k}
    {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))} :
    IsContourConfig k n hk τ ↔
      (∀ γ ∈ τ, IsContour k hk γ) ∧
        (∀ γ ∈ τ, edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1)) ∧
        (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ →
          2 < edgeSetDist k (contourSupp γ₁) (contourSupp γ₂)) ∧
        (∀ γ₁ ∈ τ, ∀ γ₂ ∈ τ, γ₁ ≠ γ₂ →
          Disjoint (contourInt k hk γ₁) (contourInt k hk γ₂)) := Iff.rfl

/-- When $V(\mathrm{supp}\,\gamma) \subseteq V_{n+1}$ and $k \ge 1$, the interior $\mathrm{Int}\,
\gamma$ lies inside $V_n$. -/
theorem IsContour.contourInt_subset_cayleyBall {k n : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : IsContour k hk γ)
    (hsupp : edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1)) :
    contourInt k hk γ ⊆ cayleyBall k n := by
  intro x hx
  obtain ⟨z, hz, hzmax⟩ := (contourInt k hk γ).exists_max_image cayleyWordLen ⟨x, hx⟩
  obtain ⟨y, hadj, hygt⟩ := exists_directSuccessor hk z
  have hy_not : y ∉ contourInt k hk γ := fun hy ↦ (hzmax y hy).not_gt hygt
  have he : s(z, y) ∈ contourSupp γ := by
    rw [← hγ.contourInt_eq_biUnion.2]
    exact mem_edgeBoundary_mk_iff.mpr ⟨hadj, Or.inl ⟨hz, hy_not⟩⟩
  have hy_ball : y ∈ cayleyBall k (n + 1) :=
    hsupp (mem_edgeFinsetVertices_iff.mpr ⟨s(z, y), he, Sym2.mem_mk_right z y⟩)
  rw [mem_cayleyBall_iff] at hy_ball ⊢
  have hxz : cayleyWordLen x ≤ cayleyWordLen z := hzmax x hx
  omega

private lemma path_len_eq_dist {k : ℕ} {u v : CayleyGroup k}
    {p : (cayleyTree k).Walk u v} (hp : p.IsPath) :
    p.length = (cayleyTree k).dist u v := by
  obtain ⟨q, hq_path, hq_len⟩ := (cayleyTree_connected k).exists_path_of_dist u v
  rw [((cayleyTree_isTree k).existsUnique_path u v).unique hp hq_path, hq_len]

/-- Separated disjoint contours have interiors at distance at least $3$. -/
theorem dist_ge_three_of_disjoint_contourInt {k : ℕ} {hk : 1 ≤ k}
    {γ₁ γ₂ : Finset (Finset (Sym2 (CayleyGroup k)))}
    (h1 : IsContour k hk γ₁) (h2 : IsContour k hk γ₂)
    (hdist : 2 < edgeSetDist k (contourSupp γ₁) (contourSupp γ₂))
    (hdisj : Disjoint (contourInt k hk γ₁) (contourInt k hk γ₂)) :
    ∀ u ∈ contourInt k hk γ₁, ∀ v ∈ contourInt k hk γ₂, 3 ≤ (cayleyTree k).dist u v := by
  intro u hu v hv
  have hv_not1 : v ∉ contourInt k hk γ₁ := fun hv1 ↦ Finset.disjoint_left.mp hdisj hv1 hv
  have hu_not2 : u ∉ contourInt k hk γ₂ := fun hu2 ↦ Finset.disjoint_left.mp hdisj hu hu2
  obtain ⟨p, hp_path, _⟩ := (cayleyTree_connected k).exists_path_of_dist u v
  obtain ⟨e₁, he₁p, he₁b⟩ := exists_edge_in_walk_of_mem_notMem (contourInt k hk γ₁) p hu hv_not1
  obtain ⟨e₂, he₂p, he₂b⟩ :=
    exists_edge_in_walk_of_mem_notMem (contourInt k hk γ₂) p.reverse hv hu_not2
  have he₁s : e₁ ∈ contourSupp γ₁ := h1.contourInt_eq_biUnion.2 ▸ he₁b
  have he₂p' : e₂ ∈ p.edges := by rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he₂p
  have he₂s : e₂ ∈ contourSupp γ₂ := h2.contourInt_eq_biUnion.2 ▸ he₂b
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have ha₁p : a₁ ∈ p.support := p.fst_mem_support_of_mem_edges he₁p
      have ha₂p : a₂ ∈ p.support := p.fst_mem_support_of_mem_edges he₂p'
      have ha₁v : a₁ ∈ edgeFinsetVertices (contourSupp γ₁) :=
        mem_edgeFinsetVertices_iff.mpr ⟨s(a₁, b₁), he₁s, Sym2.mem_mk_left a₁ b₁⟩
      have ha₂v : a₂ ∈ edgeFinsetVertices (contourSupp γ₂) :=
        mem_edgeFinsetVertices_iff.mpr ⟨s(a₂, b₂), he₂s, Sym2.mem_mk_left a₂ b₂⟩
      have hge3 : 3 ≤ (cayleyTree k).dist a₁ a₂ := by
        by_contra hlt
        have hle := (edgeSetDist_le_iff h1.supp_nonempty h2.supp_nonempty 2).mpr
          ⟨a₁, ha₁v, a₂, ha₂v, by omega⟩
        omega
      have hd1 : (cayleyTree k).dist u a₁ + (cayleyTree k).dist a₁ v = p.length := by
        rw [← path_len_eq_dist (hp_path.takeUntil ha₁p),
          ← path_len_eq_dist (hp_path.dropUntil ha₁p),
          ← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hd2 : (cayleyTree k).dist u a₂ + (cayleyTree k).dist a₂ v = p.length := by
        rw [← path_len_eq_dist (hp_path.takeUntil ha₂p),
          ← path_len_eq_dist (hp_path.dropUntil ha₂p),
          ← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have htri1 := (cayleyTree_connected k).dist_triangle (u := a₁) (v := u) (w := a₂)
      have htri2 := (cayleyTree_connected k).dist_triangle (u := a₁) (v := v) (w := a₂)
      rw [SimpleGraph.dist_comm (u := a₁) (v := u)] at htri1
      rw [SimpleGraph.dist_comm (u := v) (v := a₂)] at htri2
      omega

private lemma reflTransGen_subcontour_mono {k : ℕ}
    {A B : Finset (Finset (Sym2 (CayleyGroup k)))} (hAB : A ⊆ B)
    {T₁ T₂ : Finset (Sym2 (CayleyGroup k))}
    (h : Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ A ∧ U₂ ∈ A ∧ SubcontourAdj k U₁ U₂) T₁ T₂) :
    Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ B ∧ U₂ ∈ B ∧ SubcontourAdj k U₁ U₂) T₁ T₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hbc ih =>
    exact ih.trans (Relation.ReflTransGen.single ⟨hAB hbc.1, hAB hbc.2.1, hbc.2.2⟩)

private lemma configContours_eq_of_mem_inter {k n : ℕ} {σ : CayleyGroup k → Bool}
    {γ₁ γ₂ : Finset (Finset (Sym2 (CayleyGroup k)))}
    (h1 : γ₁ ∈ configContours k n σ) (h2 : γ₂ ∈ configContours k n σ)
    {T₁ T₂ : Finset (Sym2 (CayleyGroup k))} (hT1 : T₁ ∈ γ₁) (hT2 : T₂ ∈ γ₂)
    (hadj : SubcontourAdj k T₁ T₂) : γ₁ = γ₂ := by
  have h1m := mem_configContours_iff.mp h1
  have h2m := mem_configContours_iff.mp h2
  have hT2_in_1 : T₂ ∈ γ₁ := h1m.2.2.2 T₁ hT1 T₂ (h2m.2.1 hT2) hadj
  ext U
  have hsub1 := h1m.2.1
  have hsub2 := h2m.2.1
  have hconn1 := h1m.2.2.1
  have hconn2 := h2m.2.2.1
  have hiso1 := h1m.2.2.2
  have hiso2 := h2m.2.2.2
  constructor
  · intro hU
    have hr := reflTransGen_subcontour_mono hsub1 (hconn1 T₂ hT2_in_1 U hU)
    clear hU
    induction hr with
    | refl => exact hT2
    | @tail b c _ hbc ih => exact hiso2 b ih c hbc.2.1 hbc.2.2
  · intro hU
    have hr := reflTransGen_subcontour_mono hsub2 (hconn2 T₂ hT2 U hU)
    clear hU
    induction hr with
    | refl => exact hT2_in_1
    | @tail b c _ hbc ih => exact hiso1 b ih c hbc.2.1 hbc.2.2

/-- Every spin configuration induces a valid contour configuration `configContours k n σ`. -/
theorem configContours_isContourConfig {k n : ℕ} (hk : 1 ≤ k) (σ : CayleyGroup k → Bool) :
    IsContourConfig k n hk (configContours k n σ) := by
  refine ⟨fun _ hγ ↦ isContour_of_mem_configContours hk hγ, fun γ hγ x hx ↦ ?_,
    fun γ₁ h1 γ₂ h2 hne ↦ ?_, fun γ₁ h1 γ₂ h2 hne ↦ ?_⟩
  · rw [mem_edgeFinsetVertices_iff] at hx
    obtain ⟨e, he, hxe⟩ := hx
    rw [mem_contourSupp_iff] at he
    obtain ⟨T, hT, heT⟩ := he
    have hsub := (mem_configContours_iff.mp hγ).2.1 hT
    rw [mem_configSubcontours_iff] at hsub
    obtain ⟨C, hC, rfl⟩ := hsub
    have hCsub : C ⊆ negBallVertices k n σ := (mem_treeComponents_iff.mp hC).2.1
    obtain ⟨hadj, u, hu, v, _, rfl⟩ := mem_edgeBoundary_iff.mp heT
    rw [SimpleGraph.mem_edgeSet] at hadj
    have hu_ball : cayleyWordLen u ≤ n :=
      mem_cayleyBall_iff.mp (mem_negBallVertices_iff.mp (hCsub hu)).1
    rw [mem_cayleyBall_iff]
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hu_ball.trans (Nat.le_succ n)
    · rcases cayleyTree_adj_wordLen_cases hadj with hinc | hdec <;> omega
  · by_contra hle
    have hle2 : edgeSetDist k (contourSupp γ₁) (contourSupp γ₂) ≤ 2 := by omega
    have h1c := isContour_of_mem_configContours hk h1
    have h2c := isContour_of_mem_configContours hk h2
    obtain ⟨x, hx, y, hy, hdxy⟩ :=
      (edgeSetDist_le_iff h1c.supp_nonempty h2c.supp_nonempty 2).mp hle2
    rw [mem_edgeFinsetVertices_iff] at hx hy
    obtain ⟨e₁, he₁, hxe⟩ := hx
    obtain ⟨e₂, he₂, hye⟩ := hy
    rw [mem_contourSupp_iff] at he₁ he₂
    obtain ⟨T₁, hT1, he₁T⟩ := he₁
    obtain ⟨T₂, hT2, he₂T⟩ := he₂
    have hadjT : SubcontourAdj k T₁ T₂ := subcontourAdj_iff.mpr
      ⟨x, mem_edgeFinsetVertices_iff.mpr ⟨e₁, he₁T, hxe⟩,
       y, mem_edgeFinsetVertices_iff.mpr ⟨e₂, he₂T, hye⟩, hdxy⟩
    exact hne (configContours_eq_of_mem_inter h1 h2 hT1 hT2 hadjT)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1c := isContour_of_mem_configContours hk h1
    have h2c := isContour_of_mem_configContours hk h2
    rw [h1c.contourInt_eq_biUnion.1, Finset.mem_biUnion] at hx1
    rw [h2c.contourInt_eq_biUnion.1, Finset.mem_biUnion] at hx2
    obtain ⟨T₁, hT1, hxT1⟩ := hx1
    obtain ⟨T₂, hT2, hxT2⟩ := hx2
    have hsub1 := (mem_configContours_iff.mp h1).2.1 hT1
    have hsub2 := (mem_configContours_iff.mp h2).2.1 hT2
    rw [mem_configSubcontours_iff] at hsub1 hsub2
    obtain ⟨C₁, hC1, rfl⟩ := hsub1
    obtain ⟨C₂, hC2, rfl⟩ := hsub2
    rw [edgeCutInterior_edgeBoundary hk] at hxT1 hxT2
    have hneC : C₁ ≠ C₂ := by
      rintro rfl
      apply hne
      have hadj_refl : SubcontourAdj k (edgeBoundary k C₁) (edgeBoundary k C₁) := by
        obtain ⟨u, huC⟩ := (mem_treeComponents_iff.mp hC1).1
        obtain ⟨z, hz, hzmax⟩ := C₁.exists_max_image cayleyWordLen ⟨u, huC⟩
        obtain ⟨w, hadj_zw, hwgt⟩ := exists_directSuccessor hk z
        have he_bd : s(z, w) ∈ edgeBoundary k C₁ :=
          mem_edgeBoundary_mk_iff.mpr ⟨hadj_zw, Or.inl ⟨hz, fun hwC ↦ (hzmax w hwC).not_gt hwgt⟩⟩
        refine subcontourAdj_iff.mpr ⟨z, mem_edgeFinsetVertices_iff.mpr
          ⟨s(z, w), he_bd, Sym2.mem_mk_left z w⟩, z, mem_edgeFinsetVertices_iff.mpr
          ⟨s(z, w), he_bd, Sym2.mem_mk_left z w⟩, by simp⟩
      exact configContours_eq_of_mem_inter h1 h2 hT1 hT2 hadj_refl
    exact Finset.disjoint_left.mp (treeComponents_disjoint_and_no_adj hC1 hC2 hneC).1 hxT1 hxT2

/-- Spin configuration reconstructed from a contour configuration $\tau$ (`main.tex` line 575):
`-1` (`false`) on $\bigcup_{\gamma \in \tau} \mathrm{Int}\,\gamma$ and `+1` (`true`) elsewhere. -/
noncomputable def contourToSpinConfig (k : ℕ) (hk : 1 ≤ k)
    (τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))) : CayleyGroup k → Bool := by
  classical exact fun x ↦ decide (x ∉ τ.biUnion (contourInt k hk))

@[simp, grind =] theorem contourToSpinConfig_eq_false_iff {k : ℕ} {hk : 1 ≤ k}
    {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))} {x : CayleyGroup k} :
    contourToSpinConfig k hk τ x = false ↔ ∃ γ ∈ τ, x ∈ contourInt k hk γ := by
  classical simp [contourToSpinConfig]

/-- Outside $V_n$, `contourToSpinConfig` takes spin $+1$ (`true`) whenever `IsContourConfig` holds.
-/
theorem contourToSpinConfig_of_notMem_cayleyBall {k n : ℕ} {hk : 1 ≤ k}
    {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))} (hτ : IsContourConfig k n hk τ)
    {x : CayleyGroup k} (hx : x ∉ cayleyBall k n) :
    contourToSpinConfig k hk τ x = true := by
  classical
  simp only [contourToSpinConfig, decide_eq_true_eq, Finset.mem_biUnion, not_exists, not_and]
  intro γ hγ hxγ
  exact hx ((hτ.1 γ hγ).contourInt_subset_cayleyBall (hτ.2.1 γ hγ) hxγ)

/-- Left inverse: reconstructing spins from `configContours k n σ` recovers `σ`. -/
theorem contourToSpinConfig_configContours {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true) :
    contourToSpinConfig k hk (configContours k n σ) = σ := by
  ext x
  cases hσx : σ x
  · rw [contourToSpinConfig_eq_false_iff]
    have hx_ball : x ∈ cayleyBall k n := by
      by_contra hnot
      have := hplus x hnot
      simp [hσx] at this
    have hx_neg : x ∈ negBallVertices k n σ := mem_negBallVertices_iff.mpr ⟨hx_ball, hσx⟩
    have hx_comp : x ∈ (treeComponents k (negBallVertices k n σ)).biUnion id := by
      rwa [biUnion_treeComponents]
    rw [Finset.mem_biUnion] at hx_comp
    obtain ⟨C, hC, hxC⟩ := hx_comp
    have hT_sub : edgeBoundary k C ∈ configSubcontours k n σ :=
      mem_configSubcontours_iff.mpr ⟨C, hC, rfl⟩
    let S₀ := configSubcontours k n σ
    let γ := subcontourComponent k S₀ (edgeBoundary k C)
    have hγ : γ ∈ configContours k n σ := subcontourComponent_mem_configContours hT_sub
    have hT_mem : edgeBoundary k C ∈ γ := self_mem_subcontourComponent hT_sub
    refine ⟨γ, hγ, ?_⟩
    rw [(isContour_of_mem_configContours hk hγ).contourInt_eq_biUnion.1, Finset.mem_biUnion]
    refine ⟨edgeBoundary k C, hT_mem, ?_⟩
    rwa [edgeCutInterior_edgeBoundary hk]
  · by_contra hne
    have hf : contourToSpinConfig k hk (configContours k n σ) x = false := by
      cases h : contourToSpinConfig k hk (configContours k n σ) x <;> simp_all
    rw [contourToSpinConfig_eq_false_iff] at hf
    obtain ⟨γ, hγ, hxγ⟩ := hf
    rw [(isContour_of_mem_configContours hk hγ).contourInt_eq_biUnion.1, Finset.mem_biUnion] at hxγ
    obtain ⟨T, hT, hxT⟩ := hxγ
    have hsub := (mem_configContours_iff.mp hγ).2.1 hT
    rw [mem_configSubcontours_iff] at hsub
    obtain ⟨C, hC, rfl⟩ := hsub
    rw [edgeCutInterior_edgeBoundary hk] at hxT
    have hneg := (mem_negBallVertices_iff.mp ((mem_treeComponents_iff.mp hC).2.1 hxT)).2
    simp [hσx] at hneg

/-- Right inverse: extracting `configContours` from `contourToSpinConfig τ` recovers `τ`. -/
theorem configContours_contourToSpinConfig {k n : ℕ} {hk : 1 ≤ k}
    {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k))))} (hτ : IsContourConfig k n hk τ) :
    configContours k n (contourToSpinConfig k hk τ) = τ := by
  classical
  have hneg : negBallVertices k n (contourToSpinConfig k hk τ) = τ.biUnion (contourInt k hk) := by
    ext x
    rw [mem_negBallVertices_iff, contourToSpinConfig_eq_false_iff, Finset.mem_biUnion]
    exact and_iff_right_iff_imp.mpr fun ⟨γ, hγ, hxγ⟩ ↦
      (hτ.1 γ hγ).contourInt_subset_cayleyBall (hτ.2.1 γ hγ) hxγ
  have hsub_comp : ∀ γ ∈ τ, ∀ T ∈ γ,
      edgeCutInterior k hk T ∈ treeComponents k (τ.biUnion (contourInt k hk)) := by
    intro γ hγ T hT
    have hγc := hτ.1 γ hγ
    obtain ⟨hneT, hconnT, _⟩ := hγc.2.1 T hT
    rw [mem_treeComponents_iff]
    refine ⟨hneT, fun x hx ↦ Finset.mem_biUnion.mpr ⟨γ, hγ, ?_⟩, hconnT, fun u hu v hv hadj ↦ ?_⟩
    · rw [hγc.contourInt_eq_biUnion.1]
      exact Finset.mem_biUnion.mpr ⟨T, hT, hx⟩
    · rw [Finset.mem_biUnion] at hv
      obtain ⟨γ', hγ', hvγ'⟩ := hv
      have hγ_eq : γ' = γ := by
        by_contra hne
        have h3 := dist_ge_three_of_disjoint_contourInt hγc (hτ.1 γ' hγ')
          (hτ.2.2.1 γ hγ γ' hγ' (Ne.symm hne)) (hτ.2.2.2 γ hγ γ' hγ' (Ne.symm hne))
        have huγ : u ∈ contourInt k hk γ := by
          rw [hγc.contourInt_eq_biUnion.1]
          exact Finset.mem_biUnion.mpr ⟨T, hT, hu⟩
        have hd1 : (cayleyTree k).dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have := h3 u huγ v hvγ'
        omega
      subst hγ_eq
      rw [hγc.contourInt_eq_biUnion.1, Finset.mem_biUnion] at hvγ'
      obtain ⟨T', hT', hvT'⟩ := hvγ'
      by_cases hTT' : T = T'
      · exact hTT' ▸ hvT'
      · exact absurd hadj (hγc.2.2.1 T hT T' hT' hTT' u hu v hvT').2
  have hcomp : treeComponents k (negBallVertices k n (contourToSpinConfig k hk τ)) =
      τ.biUnion fun γ ↦ γ.image (edgeCutInterior k hk) := by
    rw [hneg]
    ext C
    rw [Finset.mem_biUnion]
    constructor
    · intro hC
      obtain ⟨⟨x, hxC⟩, hCsub, _⟩ := mem_treeComponents_iff.mp hC
      have hx_u := hCsub hxC
      rw [Finset.mem_biUnion] at hx_u
      obtain ⟨γ, hγ, hxγ⟩ := hx_u
      rw [(hτ.1 γ hγ).contourInt_eq_biUnion.1, Finset.mem_biUnion] at hxγ
      obtain ⟨T, hT, hxT⟩ := hxγ
      have hT_comp := hsub_comp γ hγ T hT
      have hCeq : C = edgeCutInterior k hk T := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (treeComponents_disjoint_and_no_adj hC hT_comp hne).1 hxC hxT
      exact ⟨γ, hγ, Finset.mem_image.mpr ⟨T, hT, hCeq.symm⟩⟩
    · rintro ⟨γ, hγ, hCimg⟩
      rw [Finset.mem_image] at hCimg
      obtain ⟨T, hT, rfl⟩ := hCimg
      exact hsub_comp γ hγ T hT
  have hsubc : configSubcontours k n (contourToSpinConfig k hk τ) = τ.biUnion id := by
    rw [configSubcontours_def, hcomp]
    ext T
    simp only [Finset.mem_image, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, ⟨γ, hγ, T', hT', hC⟩, hT⟩
      have hbd := ((hτ.1 γ hγ).2.1 T' hT').2.2
      rw [← hT, ← hC, hbd]
      exact ⟨γ, hγ, hT'⟩
    · rintro ⟨γ, hγ, hT⟩
      exact ⟨edgeCutInterior k hk T, ⟨γ, hγ, T, hT, rfl⟩, ((hτ.1 γ hγ).2.1 T hT).2.2⟩
  ext γ
  rw [mem_configContours_iff, hsubc]
  constructor
  · rintro ⟨⟨T, hT⟩, hsub, hconn, hisol⟩
    have hTu : T ∈ τ.biUnion id := hsub hT
    rw [Finset.mem_biUnion] at hTu
    obtain ⟨γ', hγ', hTγ'⟩ := hTu
    have hγ'c := hτ.1 γ' hγ'
    have h_eq : γ = γ' := by
      ext U
      constructor
      · intro hU
        have hreach : ∀ {A B},
            Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ γ ∧ U₂ ∈ γ ∧ SubcontourAdj k U₁ U₂) A B →
            A ∈ γ' → B ∈ γ' := by
          intro A B hr hA
          induction hr with
          | refl => exact hA
          | @tail X Y _ hXY ih =>
            have hX := ih
            have hYu : Y ∈ τ.biUnion id := hsub hXY.2.1
            rw [Finset.mem_biUnion] at hYu
            obtain ⟨γY, hγY, hYγY⟩ := hYu
            by_cases hsame : γY = γ'
            · exact hsame ▸ hYγY
            · obtain ⟨x, hx, y, hy, hdxy⟩ := subcontourAdj_iff.mp hXY.2.2
              have hx' : x ∈ edgeFinsetVertices (contourSupp γ') := by
                obtain ⟨e, he, hxe⟩ := mem_edgeFinsetVertices_iff.mp hx
                exact mem_edgeFinsetVertices_iff.mpr ⟨e, mem_contourSupp_iff.mpr ⟨X, hX, he⟩, hxe⟩
              have hy' : y ∈ edgeFinsetVertices (contourSupp γY) := by
                obtain ⟨e, he, hye⟩ := mem_edgeFinsetVertices_iff.mp hy
                exact mem_edgeFinsetVertices_iff.mpr
                  ⟨e, mem_contourSupp_iff.mpr ⟨Y, hYγY, he⟩, hye⟩
              have hle := (edgeSetDist_le_iff hγ'c.supp_nonempty
                (hτ.1 γY hγY).supp_nonempty 2).mpr ⟨x, hx', y, hy', hdxy⟩
              have hgt := hτ.2.2.1 γ' hγ' γY hγY (Ne.symm hsame)
              omega
        exact hreach (hconn T hT U hU) hTγ'
      · intro hU
        have hreach : ∀ {A B},
            Relation.ReflTransGen (fun U₁ U₂ ↦ U₁ ∈ γ' ∧ U₂ ∈ γ' ∧ SubcontourAdj k U₁ U₂) A B →
            A ∈ γ → B ∈ γ := by
          intro A B hr hA
          induction hr with
          | refl => exact hA
          | @tail X Y _ hXY ih =>
            exact hisol X ih Y (Finset.mem_biUnion.mpr ⟨γ', hγ', hXY.2.1⟩) hXY.2.2
        exact hreach (hγ'c.2.2.2 T hTγ' U hU) hT
    exact h_eq ▸ hγ'
  · intro hγ
    have hγc := hτ.1 γ hγ
    refine ⟨hγc.1, fun T hT ↦ Finset.mem_biUnion.mpr ⟨γ, hγ, hT⟩, hγc.2.2.2,
      fun T₁ hT1 T₂ hT2 hadj ↦ ?_⟩
    rw [Finset.mem_biUnion] at hT2
    obtain ⟨γ₂, hγ₂, hT2γ⟩ := hT2
    by_cases hsame : γ₂ = γ
    · exact hsame ▸ hT2γ
    · obtain ⟨x, hx, y, hy, hdxy⟩ := subcontourAdj_iff.mp hadj
      have hx' : x ∈ edgeFinsetVertices (contourSupp γ) := by
        obtain ⟨e, he, hxe⟩ := mem_edgeFinsetVertices_iff.mp hx
        exact mem_edgeFinsetVertices_iff.mpr ⟨e, mem_contourSupp_iff.mpr ⟨T₁, hT1, he⟩, hxe⟩
      have hy' : y ∈ edgeFinsetVertices (contourSupp γ₂) := by
        obtain ⟨e, he, hye⟩ := mem_edgeFinsetVertices_iff.mp hy
        exact mem_edgeFinsetVertices_iff.mpr ⟨e, mem_contourSupp_iff.mpr ⟨T₂, hT2γ, he⟩, hye⟩
      have hle := (edgeSetDist_le_iff hγc.supp_nonempty (hτ.1 γ₂ hγ₂).supp_nonempty 2).mpr
        ⟨x, hx', y, hy', hdxy⟩
      have hgt := hτ.2.2.1 γ hγ γ₂ hγ₂ (Ne.symm hsame)
      omega

/-- Exact spin–contour bijection (`main.tex` line 575) between $+1$-boundary-extended spin
configurations on $V_n$ and valid contour configurations `IsContourConfig k n hk`. -/
noncomputable def spinToContourConfigEquiv (k n : ℕ) (hk : 1 ≤ k) :
    {σ : CayleyGroup k → Bool // ∀ x ∉ cayleyBall k n, σ x = true} ≃
      {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k)))) // IsContourConfig k n hk τ} where
  toFun σ := ⟨configContours k n σ.1, configContours_isContourConfig hk σ.1⟩
  invFun τ := ⟨contourToSpinConfig k hk τ.1, fun _ hx ↦
    contourToSpinConfig_of_notMem_cayleyBall τ.2 hx⟩
  left_inv σ := Subtype.ext (contourToSpinConfig_configContours hk σ.2)
  right_inv τ := Subtype.ext (configContours_contourToSpinConfig τ.2)

@[simp, grind =] theorem spinToContourConfigEquiv_apply {k n : ℕ} (hk : 1 ≤ k)
    (σ : {σ : CayleyGroup k → Bool // ∀ x ∉ cayleyBall k n, σ x = true}) :
    (spinToContourConfigEquiv k n hk σ :
        Finset (Finset (Finset (Sym2 (CayleyGroup k))))) =
      configContours k n σ.1 := rfl

@[simp, grind =] theorem spinToContourConfigEquiv_symm_apply {k n : ℕ} (hk : 1 ≤ k)
    (τ : {τ : Finset (Finset (Finset (Sym2 (CayleyGroup k)))) // IsContourConfig k n hk τ}) :
    ((spinToContourConfigEquiv k n hk).symm τ : CayleyGroup k → Bool) =
      contourToSpinConfig k hk τ.1 := rfl

end ContourBijection

section ImproperBallsAndUnitBallGraph

/-- Intrinsic single-contour spin configuration taking value $-1$ (`false`) on
$\mathrm{Int}\,\gamma$ and $+1$ (`true`) outside $\mathrm{Int}\,\gamma$. -/
noncomputable def contourSpinConfig (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : CayleyGroup k → Bool := by
  classical exact fun x ↦ decide (x ∉ contourInt k hk γ)

/-- Definitional unfolding of `contourSpinConfig`. -/
theorem contourSpinConfig_def (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (x : CayleyGroup k) :
    contourSpinConfig k hk γ x = by classical exact decide (x ∉ contourInt k hk γ) := rfl

@[simp, grind =] theorem contourSpinConfig_eq_true_iff {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {x : CayleyGroup k} :
    contourSpinConfig k hk γ x = true ↔ x ∉ contourInt k hk γ := by
  classical simp [contourSpinConfig_def]

@[simp, grind =] theorem contourSpinConfig_eq_false_iff {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {x : CayleyGroup k} :
    contourSpinConfig k hk γ x = false ↔ x ∈ contourInt k hk γ := by
  classical simp [contourSpinConfig_def]

/-- Improper $+$-balls $\mathrm{imp}_i^+ \gamma$ of a contour $\gamma$ (`main.tex` line 566). -/
noncomputable def impPlusBalls (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (i : ℕ) : Finset (unitBallSet k) := by
  classical
  exact (ballDomain k (edgeFinsetVertices (contourSupp γ))).filter fun b ↦
    contourSpinConfig k hk γ (unitBallCenter b) = true ∧
      flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) = i

/-- Membership in `impPlusBalls k hk γ i`. -/
@[simp, grind =] theorem mem_impPlusBalls_iff {k i : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {b : unitBallSet k} :
    b ∈ impPlusBalls k hk γ i ↔
      b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) ∧
        contourSpinConfig k hk γ (unitBallCenter b) = true ∧
          flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) = i := by
  classical simp [impPlusBalls]

/-- Improper $-$-balls $\mathrm{imp}_i^- \gamma$ of a contour $\gamma$ (`main.tex` line 566). -/
noncomputable def impMinusBalls (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (i : ℕ) : Finset (unitBallSet k) := by
  classical
  exact (ballDomain k (edgeFinsetVertices (contourSupp γ))).filter fun b ↦
    contourSpinConfig k hk γ (unitBallCenter b) = false ∧
      flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) = i

/-- Membership in `impMinusBalls k hk γ i`. -/
@[simp, grind =] theorem mem_impMinusBalls_iff {k i : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {b : unitBallSet k} :
    b ∈ impMinusBalls k hk γ i ↔
      b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) ∧
        contourSpinConfig k hk γ (unitBallCenter b) = false ∧
          flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) = i := by
  classical simp [impMinusBalls]

/-- Full improper ball set $\mathrm{imp}\,\gamma = \bigcup_{i=1}^{k+1} \mathrm{imp}_i^+ \gamma
\cup \bigcup_{i=0}^{k+1} \mathrm{imp}_i^- \gamma$ (`main.tex` line 567). -/
noncomputable def impBalls (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : Finset (unitBallSet k) := by
  classical
  exact (Finset.Icc 1 (k + 1)).biUnion (impPlusBalls k hk γ) ∪
    (Finset.Icc 0 (k + 1)).biUnion (impMinusBalls k hk γ)

/-- Membership in `impBalls k hk γ`. -/
@[simp, grind =] theorem mem_impBalls_iff {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} {b : unitBallSet k} :
    b ∈ impBalls k hk γ ↔
      (∃ i ∈ Finset.Icc 1 (k + 1), b ∈ impPlusBalls k hk γ i) ∨
        (∃ i ∈ Finset.Icc 0 (k + 1), b ∈ impMinusBalls k hk γ i) := by
  classical simp [impBalls]

/-- Contour length $|\gamma| = |\mathrm{imp}\,\gamma|$ (`main.tex` line 568). -/
noncomputable def contourLen (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) : ℕ :=
  (impBalls k hk γ).card

/-- Definitional unfolding of `contourLen`. -/
theorem contourLen_def (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) :
    contourLen k hk γ = (impBalls k hk γ).card := rfl

/-- Contour-erasure map $\chi_\gamma(\sigma_n)$ (`main.tex` lines 600–605): resets spins in
$\mathrm{Int}\,\gamma$ to $+1$ and leaves all other spins unchanged. -/
noncomputable def contourErase (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (σ : CayleyGroup k → Bool) :
    CayleyGroup k → Bool :=
  fun x ↦ @ite Bool (x ∈ contourInt k hk γ) (Classical.propDecidable _) true (σ x)

/-- Definitional unfolding of `contourErase`. -/
theorem contourErase_def (k : ℕ) (hk : 1 ≤ k)
    (γ : Finset (Finset (Sym2 (CayleyGroup k)))) (σ : CayleyGroup k → Bool) (x : CayleyGroup k) :
    contourErase k hk γ σ x =
      @ite Bool (x ∈ contourInt k hk γ) (Classical.propDecidable _) true (σ x) := rfl

@[simp, grind =] theorem contourErase_of_mem {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (σ : CayleyGroup k → Bool)
    {x : CayleyGroup k} (hx : x ∈ contourInt k hk γ) :
    contourErase k hk γ σ x = true := by
  classical simp [contourErase, hx]

@[simp, grind =] theorem contourErase_of_notMem {k : ℕ} {hk : 1 ≤ k}
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (σ : CayleyGroup k → Bool)
    {x : CayleyGroup k} (hx : x ∉ contourInt k hk γ) :
    contourErase k hk γ σ x = σ x := by
  classical simp [contourErase, hx]

/-- On any ball $b \in M_{V(\mathrm{supp}\,\gamma)}$ of a contour $\gamma \in \tau(\sigma_n)$,
$\sigma$ coincides pointwise with the single-contour configuration `contourSpinConfig k hk γ`. -/
theorem eq_contourSpinConfig_on_ballDomain_supp {k n : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ)
    {b : unitBallSet k} (hb : b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ))) :
    ∀ x ∈ b.1, σ x = contourSpinConfig k hk γ x := by
  classical
  have hτ := configContours_isContourConfig (n := n) hk σ
  have hγc := hτ.1 γ hγ
  rw [mem_ballDomain_iff] at hb
  obtain ⟨w, hw⟩ := hb
  rw [Finset.mem_inter] at hw
  intro x hx
  have hdist_wx : (cayleyTree k).dist w x ≤ 2 := by
    have h1 := mem_unitBall_iff.mp (by rw [unitBall_unitBallCenter b]; exact hw.1)
    have h2 := mem_unitBall_iff.mp (by rw [unitBall_unitBallCenter b]; exact hx)
    have htri := (cayleyTree_connected k).dist_triangle (u := w) (v := unitBallCenter b) (w := x)
    rw [SimpleGraph.dist_comm (u := w) (v := unitBallCenter b)] at htri
    omega
  rw [← contourToSpinConfig_configContours hk hplus]
  by_cases hxγ : x ∈ contourInt k hk γ
  · simp [contourSpinConfig, hxγ, contourToSpinConfig_eq_false_iff.mpr ⟨γ, hγ, hxγ⟩]
  · simp only [contourSpinConfig, hxγ, not_false_eq_true, decide_true]
    by_contra hne
    have hf : contourToSpinConfig k hk (configContours k n σ) x = false := by
      cases h : contourToSpinConfig k hk (configContours k n σ) x <;> simp_all
    rw [contourToSpinConfig_eq_false_iff] at hf
    obtain ⟨γ', hγ', hxγ'⟩ := hf
    have hne_γγ' : γ ≠ γ' := fun heq ↦ hxγ (heq ▸ hxγ')
    have h3_int := dist_ge_three_of_disjoint_contourInt hγc (hτ.1 γ' hγ')
      (hτ.2.2.1 γ hγ γ' hγ' hne_γγ') (hτ.2.2.2 γ hγ γ' hγ' hne_γγ')
    have hw_not_γ' : w ∉ contourInt k hk γ' := by
      intro hwγ'
      obtain ⟨e, he, hwe⟩ := mem_edgeFinsetVertices_iff.mp hw.2
      have he_bd : e ∈ edgeBoundary k (contourInt k hk γ) := hγc.contourInt_eq_biUnion.2 ▸ he
      obtain ⟨hadj, a, ha, _, _, rfl⟩ := mem_edgeBoundary_iff.mp he_bd
      rw [SimpleGraph.mem_edgeSet] at hadj
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · have := h3_int w ha w hwγ'
        simp at this
      · have hda := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have := h3_int a ha w hwγ'
        omega
    obtain ⟨p, hp_path, _⟩ := (cayleyTree_connected k).exists_path_of_dist w x
    obtain ⟨e', he'p, he'b⟩ :=
      exists_edge_in_walk_of_mem_notMem (contourInt k hk γ') p.reverse hxγ' hw_not_γ'
    have he's : e' ∈ contourSupp γ' := (hτ.1 γ' hγ').contourInt_eq_biUnion.2 ▸ he'b
    have he'p' : e' ∈ p.edges := by
      rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'p
    induction e' using Sym2.ind with
    | _ u' v' =>
      have hu'p : u' ∈ p.support := p.fst_mem_support_of_mem_edges he'p'
      have hu'v : u' ∈ edgeFinsetVertices (contourSupp γ') :=
        mem_edgeFinsetVertices_iff.mpr ⟨s(u', v'), he's, Sym2.mem_mk_left u' v'⟩
      have hle2 : (cayleyTree k).dist w u' ≤ 2 := by
        have hp1 : (cayleyTree k).dist w u' ≤ (p.takeUntil u' hu'p).length :=
          SimpleGraph.dist_le _
        have hp2 :
            (p.takeUntil u' hu'p).length + (p.dropUntil u' hu'p).length = p.length := by
          rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
        omega
      have hle_dist := (edgeSetDist_le_iff hγc.supp_nonempty (hτ.1 γ' hγ').supp_nonempty 2).mpr
        ⟨w, hw.2, u', hu'v, hle2⟩
      have hgt := hτ.2.2.1 γ hγ γ' hγ' hne_γγ'
      omega

/-- On every ball in $M_{V(\mathrm{supp}\,\gamma)}$, `impPlusBalls k hk γ i` coincides with
$\partial_i^+(\sigma_n) \cap M_{V(\mathrm{supp}\,\gamma)}$ for any $\sigma_n \in \Omega_\gamma$. -/
theorem impPlusBalls_eq_filter_boundaryPlusBalls {k n i : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    impPlusBalls k hk γ i =
      (boundaryPlusBalls k n σ i).filter
        fun b ↦ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
  classical
  have hτ := configContours_isContourConfig (n := n) hk σ
  have hsub_ball : edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1) := hτ.2.1 γ hγ
  ext b
  rw [impPlusBalls, Finset.mem_filter, Finset.mem_filter, mem_boundaryPlusBalls_iff]
  constructor
  · rintro ⟨hb, hc, hcnt⟩
    have hdom : b ∈ ballDomain k (cayleyBall k (n + 2)) :=
      ballDomain_mono (hsub_ball.trans (cayleyBall_mono (by omega))) hb
    have heq := eq_contourSpinConfig_on_ballDomain_supp hk hplus hγ hb
    have hceq : σ (unitBallCenter b) = contourSpinConfig k hk γ (unitBallCenter b) :=
      heq _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)
    have hcnt_eq : flippedNeighborCount k σ (unitBallCenter b) =
        flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) := by
      simp only [flippedNeighborCount_def]
      congr 1
      refine Finset.filter_congr fun x hx ↦ ?_
      have hxb : x ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx
      rw [heq x hxb, hceq]
    exact ⟨⟨hdom, hceq.trans hc, hcnt_eq.trans hcnt⟩, hb⟩
  · rintro ⟨⟨_, hc, hcnt⟩, hb⟩
    have heq := eq_contourSpinConfig_on_ballDomain_supp hk hplus hγ hb
    have hceq : contourSpinConfig k hk γ (unitBallCenter b) = σ (unitBallCenter b) :=
      (heq _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)).symm
    have hcnt_eq : flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) =
        flippedNeighborCount k σ (unitBallCenter b) := by
      simp only [flippedNeighborCount_def]
      congr 1
      refine Finset.filter_congr fun x hx ↦ ?_
      have hxb : x ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx
      rw [heq x hxb, hceq]
    exact ⟨hb, hceq.trans hc, hcnt_eq.trans hcnt⟩

/-- On every ball in $M_{V(\mathrm{supp}\,\gamma)}$, `impMinusBalls k hk γ i` coincides with
$\partial_i^-(\sigma_n) \cap M_{V(\mathrm{supp}\,\gamma)}$ for any $\sigma_n \in \Omega_\gamma$. -/
theorem impMinusBalls_eq_filter_boundaryMinusBalls {k n i : ℕ} (hk : 1 ≤ k)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    impMinusBalls k hk γ i =
      (boundaryMinusBalls k n σ i).filter
        fun b ↦ b ∈ ballDomain k (edgeFinsetVertices (contourSupp γ)) := by
  classical
  have hτ := configContours_isContourConfig (n := n) hk σ
  have hsub_ball : edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall k (n + 1) := hτ.2.1 γ hγ
  ext b
  rw [impMinusBalls, Finset.mem_filter, Finset.mem_filter, mem_boundaryMinusBalls_iff]
  constructor
  · rintro ⟨hb, hc, hcnt⟩
    have hdom : b ∈ ballDomain k (cayleyBall k (n + 2)) :=
      ballDomain_mono (hsub_ball.trans (cayleyBall_mono (by omega))) hb
    have heq := eq_contourSpinConfig_on_ballDomain_supp hk hplus hγ hb
    have hceq : σ (unitBallCenter b) = contourSpinConfig k hk γ (unitBallCenter b) :=
      heq _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)
    have hcnt_eq : flippedNeighborCount k σ (unitBallCenter b) =
        flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) := by
      simp only [flippedNeighborCount_def]
      congr 1
      refine Finset.filter_congr fun x hx ↦ ?_
      have hxb : x ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx
      rw [heq x hxb, hceq]
    exact ⟨⟨hdom, hceq.trans hc, hcnt_eq.trans hcnt⟩, hb⟩
  · rintro ⟨⟨_, hc, hcnt⟩, hb⟩
    have heq := eq_contourSpinConfig_on_ballDomain_supp hk hplus hγ hb
    have hceq : contourSpinConfig k hk γ (unitBallCenter b) = σ (unitBallCenter b) :=
      (heq _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)).symm
    have hcnt_eq : flippedNeighborCount k (contourSpinConfig k hk γ) (unitBallCenter b) =
        flippedNeighborCount k σ (unitBallCenter b) := by
      simp only [flippedNeighborCount_def]
      congr 1
      refine Finset.filter_congr fun x hx ↦ ?_
      have hxb : x ∈ b.1 := by
        rw [← unitBall_unitBallCenter b]; exact Finset.mem_insert_of_mem hx
      rw [heq x hxb, hceq]
    exact ⟨hb, hceq.trans hc, hcnt_eq.trans hcnt⟩

/-- Erasing a contour $\gamma \in \tau(\sigma_n)$ preserves $+1$ outside $V_n$ and removes
$\gamma$ from the contour configuration: $\tau(\chi_\gamma(\sigma_n)) = \tau(\sigma_n) \setminus
\{\gamma\}$. -/
theorem configContours_contourErase {k n : ℕ} (hk : 1 ≤ k) {σ : CayleyGroup k → Bool}
    (hplus : ∀ x ∉ cayleyBall k n, σ x = true)
    {γ : Finset (Finset (Sym2 (CayleyGroup k)))} (hγ : γ ∈ configContours k n σ) :
    (∀ x ∉ cayleyBall k n, contourErase k hk γ σ x = true) ∧
      configContours k n (contourErase k hk γ σ) = (configContours k n σ).erase γ := by
  classical
  have hτ := configContours_isContourConfig (n := n) hk σ
  have hplus' : ∀ x ∉ cayleyBall k n, contourErase k hk γ σ x = true := by
    intro x hx
    by_cases hxγ : x ∈ contourInt k hk γ
    · exact contourErase_of_mem σ hxγ
    · rw [contourErase_of_notMem σ hxγ]; exact hplus x hx
  have herase_eq : contourErase k hk γ σ =
      contourToSpinConfig k hk ((configContours k n σ).erase γ) := by
    ext x
    have hσ := congrFun (contourToSpinConfig_configContours hk hplus) x
    by_cases hxγ : x ∈ contourInt k hk γ
    · rw [contourErase_of_mem σ hxγ]
      by_contra hne
      have hf : contourToSpinConfig k hk ((configContours k n σ).erase γ) x = false := by
        cases h : contourToSpinConfig k hk ((configContours k n σ).erase γ) x <;> simp_all
      rw [contourToSpinConfig_eq_false_iff] at hf
      obtain ⟨γ', hγ', hxγ'⟩ := hf
      have hne' := (Finset.mem_erase.mp hγ').1
      have hmem' := (Finset.mem_erase.mp hγ').2
      exact Finset.disjoint_left.mp (hτ.2.2.2 γ' hmem' γ hγ hne') hxγ' hxγ
    · rw [contourErase_of_notMem σ hxγ, ← hσ]
      cases h1 : contourToSpinConfig k hk (configContours k n σ) x <;>
        cases h2 : contourToSpinConfig k hk ((configContours k n σ).erase γ) x
      · rfl
      · rw [contourToSpinConfig_eq_false_iff] at h1
        obtain ⟨γ', hγ', hxγ'⟩ := h1
        have hne' : γ' ≠ γ := fun heq ↦ hxγ (heq ▸ hxγ')
        have h2f :=
          contourToSpinConfig_eq_false_iff.mpr ⟨γ', Finset.mem_erase.mpr ⟨hne', hγ'⟩, hxγ'⟩
        simp [h2] at h2f
      · rw [contourToSpinConfig_eq_false_iff] at h2
        obtain ⟨γ', hγ', hxγ'⟩ := h2
        have h1f := contourToSpinConfig_eq_false_iff.mpr
          ⟨γ', (Finset.mem_erase.mp hγ').2, hxγ'⟩
        simp [h1] at h1f
      · rfl
  have hτ' : IsContourConfig k n hk ((configContours k n σ).erase γ) :=
    ⟨fun _ h ↦ hτ.1 _ (Finset.mem_erase.mp h).2,
     fun _ h ↦ hτ.2.1 _ (Finset.mem_erase.mp h).2,
     fun _ h1 _ h2 ↦ hτ.2.2.1 _ (Finset.mem_erase.mp h1).2 _ (Finset.mem_erase.mp h2).2,
     fun _ h1 _ h2 ↦ hτ.2.2.2 _ (Finset.mem_erase.mp h1).2 _ (Finset.mem_erase.mp h2).2⟩
  refine ⟨hplus', ?_⟩
  rw [herase_eq, configContours_contourToSpinConfig hτ']

/-- Edges of $\Gamma^k$ lying inside a unit ball $b \in M$. -/
noncomputable def unitBallEdges (k : ℕ) (b : unitBallSet k) : Finset (Sym2 (CayleyGroup k)) :=
  inducedEdges k b.1

/-- Definitional unfolding of `unitBallEdges`. -/
theorem unitBallEdges_def (k : ℕ) (b : unitBallSet k) :
    unitBallEdges k b = inducedEdges k b.1 := rfl

@[simp, grind =] theorem mem_unitBallEdges_iff {k : ℕ} {b : unitBallSet k}
    {e : Sym2 (CayleyGroup k)} :
    e ∈ unitBallEdges k b ↔ e ∈ (cayleyTree k).edgeSet ∧ ∀ x ∈ e, x ∈ b.1 :=
  mem_inducedEdges_iff

/-- Graph $G(M)$ on the set $M$ of unit balls (`main.tex` line 577): two unit balls $b, b' \in M$
are adjacent iff they are distinct and share an edge of $\Gamma^k$. -/
def unitBallGraph (k : ℕ) : SimpleGraph (unitBallSet k) where
  Adj b₁ b₂ := b₁ ≠ b₂ ∧ ¬ Disjoint (unitBallEdges k b₁) (unitBallEdges k b₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma center_mem_edge_of_unitBallEdges {k : ℕ} {c u v : CayleyGroup k}
    (hadj : (cayleyTree k).Adj u v) (hu : u ∈ unitBall k c) (hv : v ∈ unitBall k c) :
    c = u ∨ c = v := by
  rw [unitBall_def, Finset.mem_insert, mem_directNeighbors_iff] at hu hv
  rcases hu with rfl | h1
  · exact Or.inl rfl
  · rcases hv with rfl | h2
    · exact Or.inr rfl
    · exfalso
      let p1 : (cayleyTree k).Walk c u := SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil
      let p2 : (cayleyTree k).Walk c u :=
        SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)
      have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p1, h1.ne])
      have hp2 : p2.IsPath := SimpleGraph.Walk.IsPath.mk' (by
        simp [p2, h2.ne, hadj.ne.symm, h1.ne])
      have hlen := congrArg SimpleGraph.Walk.length
        (((cayleyTree_isTree k).existsUnique_path c u).unique hp1 hp2)
      simp [p1, p2] at hlen

/-- Two distinct unit balls $b_{c_1}, b_{c_2}$ share an edge iff their centers are adjacent in
$\Gamma^k$. -/
@[simp, grind =] theorem unitBallGraph_adj_iff {k : ℕ} (hk : 1 ≤ k) {c₁ c₂ : CayleyGroup k} :
    (unitBallGraph k).Adj (unitBallEquiv hk c₁) (unitBallEquiv hk c₂) ↔
      (cayleyTree k).Adj c₁ c₂ := by
  classical
  change (unitBallEquiv hk c₁ ≠ unitBallEquiv hk c₂ ∧
    ¬ Disjoint (unitBallEdges k (unitBallEquiv hk c₁))
      (unitBallEdges k (unitBallEquiv hk c₂))) ↔ _
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨hne, e, he1, he2⟩
    have hcne : c₁ ≠ c₂ := fun h ↦ hne (congrArg (unitBallEquiv hk) h)
    rw [unitBallEdges, mem_inducedEdges_iff] at he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (cayleyTree k).Adj u v := he1.1
      have hu1 : u ∈ unitBall k c₁ := by
        simpa [unitBallEquiv_coe] using he1.2 u (Sym2.mem_mk_left u v)
      have hv1 : v ∈ unitBall k c₁ := by
        simpa [unitBallEquiv_coe] using he1.2 v (Sym2.mem_mk_right u v)
      have hu2 : u ∈ unitBall k c₂ := by
        simpa [unitBallEquiv_coe] using he2.2 u (Sym2.mem_mk_left u v)
      have hv2 : v ∈ unitBall k c₂ := by
        simpa [unitBallEquiv_coe] using he2.2 v (Sym2.mem_mk_right u v)
      have hc1_mem := center_mem_edge_of_unitBallEdges hadj hu1 hv1
      have hc2_mem := center_mem_edge_of_unitBallEdges hadj hu2 hv2
      rcases hc1_mem with rfl | rfl <;> rcases hc2_mem with rfl | rfl
      · exact absurd rfl hcne
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hcne
  · intro hadj
    refine ⟨fun h ↦ hadj.ne ((unitBallEquiv hk).injective h), s(c₁, c₂), ?_, ?_⟩
    · rw [unitBallEdges, mem_inducedEdges_iff]
      refine ⟨hadj, fun x hx ↦ ?_⟩
      rw [unitBallEquiv_coe]
      rcases Sym2.mem_iff.mp hx with hxc | hxv
      · rw [hxc]; exact self_mem_unitBall k c₁
      · rw [hxv]; exact adj_mem_unitBall hadj
    · rw [unitBallEdges, mem_inducedEdges_iff]
      refine ⟨hadj, fun x hx ↦ ?_⟩
      rw [unitBallEquiv_coe]
      rcases Sym2.mem_iff.mp hx with hxc | hxv
      · rw [hxc]; exact adj_mem_unitBall hadj.symm
      · rw [hxv]; exact self_mem_unitBall k c₂

/-- Graph isomorphism $G(M) \simeq \Gamma^k$ for $k \ge 1$ (`main.tex` line 578). -/
noncomputable def unitBallGraphIso (k : ℕ) (hk : 1 ≤ k) :
    cayleyTree k ≃g unitBallGraph k where
  toEquiv := unitBallEquiv hk
  map_rel_iff' := unitBallGraph_adj_iff hk

@[simp, grind =] theorem unitBallGraphIso_apply {k : ℕ} (hk : 1 ≤ k) (c : CayleyGroup k) :
    unitBallGraphIso k hk c = unitBallEquiv hk c := rfl

@[simp, grind =] theorem unitBallGraphIso_symm_apply {k : ℕ} (hk : 1 ≤ k) (b : unitBallSet k) :
    (unitBallGraphIso k hk).symm b = unitBallCenter b := rfl

/-- For $k \ge 1$, the unit-ball graph $G(M)$ is a combinatorial tree. -/
theorem isTree_unitBallGraph (k : ℕ) (hk : 1 ≤ k) : (unitBallGraph k).IsTree :=
  (unitBallGraphIso k hk).isTree_iff.mp (cayleyTree_isTree k)

/-- Local finiteness of $G(M)$ for $k \ge 1$. -/
@[instance_reducible] noncomputable def instLocallyFiniteUnitBallGraph (k : ℕ) (hk : 1 ≤ k) :
    (unitBallGraph k).LocallyFinite := by
  classical
  intro b
  have hsub : (unitBallGraph k).neighborSet b =
      (unitBallEquiv hk) '' (cayleyTree k).neighborSet ((unitBallEquiv hk).symm b) := by
    ext b'
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro h
      refine ⟨(unitBallEquiv hk).symm b', ?_, Equiv.apply_symm_apply _ _⟩
      rwa [← unitBallGraph_adj_iff hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rintro ⟨c', hc', rfl⟩
      rw [← Equiv.apply_symm_apply (unitBallEquiv hk) b]
      exact (unitBallGraph_adj_iff hk).mpr hc'
  rw [hsub]
  exact Set.Finite.fintype (Set.Finite.image _ (Set.toFinite _))

/-- For $k \ge 1$, every vertex of $G(M)$ has degree $k + 1$. -/
theorem isRegularOfDegree_unitBallGraph (k : ℕ) (hk : 1 ≤ k) :
    @SimpleGraph.IsRegularOfDegree _ (unitBallGraph k) (instLocallyFiniteUnitBallGraph k hk)
      (k + 1) := by
  let _ : (unitBallGraph k).LocallyFinite := instLocallyFiniteUnitBallGraph k hk
  intro b
  have hdeg := (unitBallGraphIso k hk).degree_eq ((unitBallEquiv hk).symm b)
  change (unitBallGraph k).degree (unitBallEquiv hk ((unitBallEquiv hk).symm b)) =
    (cayleyTree k).degree ((unitBallEquiv hk).symm b) at hdeg
  rw [Equiv.apply_symm_apply] at hdeg
  rw [hdeg]
  exact cayleyTree_isRegularOfDegree k _

end ImproperBallsAndUnitBallGraph

end Papers.arxiv_2303_03045
