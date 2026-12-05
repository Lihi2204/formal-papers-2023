module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.BoundaryExtension
public import Papers.arxiv_2306_00010.TrainingAndExplainability

/-!
# Boundary-Extended SMNN Classifier, Continuity, and Consistency

Formalizes the boundary-extended SMNN classifier $\varphi_U$, its continuity (Lemma 1),
classification consistency (Lemma 2 and repaired Lemma 3), and the cross-entropy gradient
instantiation of Theorem 1 from Sections 3–4 of
Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz (`arXiv:2306.00010v1`):

- Boundary-extended SMNN classifier `smnnPhiU` ($\varphi_U(x) = \mathrm{softmax}(P \xi_U(x))$) and
  target-simplex membership `smnnPhiU_mem_space` ($\varphi_U(x) \in |L|$).
- **Lemma 1 (`Continuity`, classifier form)**: continuity of $\varphi_U$ on $B^n$
  (`continuousOn_smnnPhiU`).
- **Lemma 2 (`Consistence`)**: agreement of $\arg\max \varphi_U(x)$ and $\arg\max \varphi(x)$ on
  $|\mathrm{Del}(V)|$ when $U = V$ (`consistence_argmax_eq`, `consistence_argmax_eq_of_le`).
- **Repaired Lemma 3**: agreement of $\arg\max \varphi_U(x)$ and
  $\arg\max \varphi(x)$ on $|K_U| \subseteq |K_{V \cup P}|$ when every face $\sigma \in K_U$ is
  either a face of $K_{V \cup P}$ or monochromatic with every intersecting face of $K_{V \cup P}$
  contained in $V$ and carrying the same class label (`optimum_subcomplex_argmax_eq`).
- **Theorem 1 (`\label{th:1}`, instantiated on $\varphi_U$ and $\xi_U$)**: exact cross-entropy
  weight partial derivative on `smnnExtFeatureVec` and `oneHotVec (label v)`
  (`hasDerivAt_smnnLoss_smnnPhiU`).

## Main declarations

- `Papers.arxiv_2306_00010.smnnPhiU`, `Papers.arxiv_2306_00010.smnnPhiU_def`,
  `Papers.arxiv_2306_00010.smnnPhiU_mem_space`,
  `Papers.arxiv_2306_00010.continuousOn_smnnPhiU`
- `Papers.arxiv_2306_00010.consistence_argmax_eq`,
  `Papers.arxiv_2306_00010.consistence_argmax_eq_of_le`
- `Papers.arxiv_2306_00010.optimum_subcomplex_argmax_eq`
- `Papers.arxiv_2306_00010.hasDerivAt_smnnLoss_smnnPhiU`

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Sections `\ref{sec:unknown}` &
  `\ref{sec:train}`:
  - Extended classifier $\varphi_U$ & simplex range $|L|$ (`main.tex` lines 355, 600):
    `smnnPhiU`, `smnnPhiU_def`, `smnnPhiU_mem_space`.
  - Lemma 1 (`Continuity`, classifier form): `continuousOn_smnnPhiU`.
  - Lemma 2 (`Consistence`): `consistence_argmax_eq`, `consistence_argmax_eq_of_le`.
  - Lemma 3 (`\label{lemma:smnn-optimo}`, repaired): `optimum_subcomplex_argmax_eq`.
  - Theorem 1 (`\label{th:1}`, on $\varphi_U$ and $\xi_U$): `hasDerivAt_smnnLoss_smnnPhiU`.

## Formalization notes

- The unguarded statement of Lemma 3 (`\label{lemma:smnn-optimo}`, `main.tex` lines 504–524) omits
  the interior homogeneity requirement that simplices of $K_{V \cup P}$ meeting a non-shared face
  $\sigma \in K_U$ lie inside $V$ and share $\sigma$'s class label; `optimum_subcomplex_argmax_eq`
  includes this condition directly (`hlocal`), while
  `Papers/arxiv_2306_00010/Counterexamples.lean` formalizes a counterexample to the unguarded
  statement.
-/

@[expose] public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators

section ClassifierAndConsistency

variable {n k m : ℕ}

/-- Support-set SMNN classifier
$\varphi_U(x) = \mathrm{softmax}(\mathcal{M}_U \cdot \xi_U(x))$ on $B^n$ (Section 3). -/
noncomputable def smnnPhiU (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (P : Matrix (Fin k) (Fin m) ℝ) (x : Euc n) : Fin k → ℝ :=
  softmax (P.mulVec (smnnExtFeatureVec K R ω x))

/-- Unfolding formula for `smnnPhiU`. -/
theorem smnnPhiU_def (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (P : Matrix (Fin k) (Fin m) ℝ) (x : Euc n) :
    smnnPhiU K R ω P x = softmax (P.mulVec (smnnExtFeatureVec K R ω x)) := rfl

/-- For every $x \in \mathbb{R}^n$, $\varphi_U(x)$ lies in the target probability simplex $|L|$
(Section 3). -/
theorem smnnPhiU_mem_space [NeZero k] (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (P : Matrix (Fin k) (Fin m) ℝ) (x : Euc n) :
    WithLp.toLp 2 (smnnPhiU K R ω P x) ∈ (classificationTargetComplex k).space := by
  rw [classificationTargetComplex_space_eq_probSimplex, smnnPhiU_def]
  exact ⟨fun j ↦ softmax_nonneg _ j, sum_softmax_eq_one _⟩

/-- Continuity of the induced classifier $\varphi_U$ on $B^n = \mathrm{closedBall}(0, R)$
(Section 3). -/
theorem continuousOn_smnnPhiU [NeZero k] {K : SimplicialComplex ℝ (Euc n)} {R : ℝ}
    (hK : K.faces.Finite) (hconv : Convex ℝ K.space) (hzero : K.space ∈ nhds (0 : Euc n))
    (hR : 0 < R) (hball : K.space ⊆ Metric.ball 0 R)
    (ω : Fin m → Euc n) (P : Matrix (Fin k) (Fin m) ℝ) :
    ContinuousOn (smnnPhiU K R ω P) (Metric.closedBall 0 R) := by
  have hlin : Continuous (fun ξ : Fin m → ℝ ↦ P.mulVec ξ) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      exact (continuous_const.mul (continuous_apply t)).add ih
  exact continuous_softmax.comp_continuousOn
    (hlin.comp_continuousOn (continuousOn_smnnExtFeatureVec hK hconv hzero hR hball ω))

/-- **Lemma 2 (`Consistence`, Section 3)**: When $U = V$ (enumerated injectively by $\omega$),
$\varphi^{(0)} : V \cup P \to W^{k+1}$ assigns `oneHotVec (label v).succ` on $V$ and the unknown
label `oneHotVec 0` on surrounding polytope vertices outside $V$, and
$\varphi_U^{(0)}(u) = \mathrm{oneHotVec}(\mathrm{label}\ u)$ on $U$, the predicted maximizing
labels of $\varphi_U(x)$ and $\varphi(x)$ agree for every $x \in |\mathrm{Del}(V)|$. -/
theorem consistence_argmax_eq [NeZero k]
    (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (hinj : Function.Injective ω)
    (hK_vert : K.vertices ⊆ Set.range ω)
    (Poly : Finset (Euc n)) (label : Euc n → Fin k)
    {x : Euc n} (hx : x ∈ K.space) :
    argmaxSet (smnnPhiU K R ω
      (smnnWeightMatrix ω (fun u ↦ oneHotVec (label u))) x) =
    {j : Fin k | j.succ ∈ argmaxSet (fun h : Fin (k + 1) ↦
      simplicialMap K (Finset.univ.image ω ∪ Poly)
        (classificationVertexMap (Finset.univ.image ω) label) x h)} := by
  set V := Finset.univ.image ω
  set φ₀ := classificationVertexMap V label
  set φU₀ : Euc n → Euc k := fun u ↦ oneHotVec (label u)
  have hKV : K.vertices ⊆ (V : Set (Euc n)) := by
    simpa [V, Finset.coe_image] using hK_vert
  have hKVPoly : K.vertices ⊆ ((V ∪ Poly : Finset (Euc n)) : Set (Euc n)) :=
    hKV.trans (by simp)
  have h0 : simplicialMap K (V ∪ Poly) φ₀ x 0 = 0 := by
    rw [simplicialMap_def, ← Finset.sum_subset Finset.subset_union_left (fun v _ hvV ↦ by
      rw [baryCoordComplex_eq_zero_of_notMem_vertices (fun hmem ↦ hvV (hKV hmem)), zero_smul])]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp [φ₀, classificationVertexMap_of_mem label hv, eq_comm, Fin.succ_ne_zero]
  have hsucc : ∀ j : Fin k,
      ((smnnWeightMatrix ω φU₀).mulVec (smnnExtFeatureVec K R ω x)) j =
        simplicialMap K (V ∪ Poly) φ₀ x j.succ := by
    intro j
    have hfeat : smnnExtFeatureVec K R ω x = smnnFeatureVec K ω x := by
      ext t
      exact congr_fun (extBaryCoord_eq_of_mem_space K R hx) (ω t)
    rw [hfeat]
    have heval := congr_arg (fun y : Euc k ↦ y j)
      (smnnEval_eq_simplicialMap K ω hinj φU₀ x)
    simp only [smnnEval_apply] at heval
    rw [heval, simplicialMap_def, simplicialMap_def,
      ← Finset.sum_subset Finset.subset_union_left (fun v _ hvV ↦ by
        rw [baryCoordComplex_eq_zero_of_notMem_vertices (fun hmem ↦ hvV (hKV hmem)), zero_smul])]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [φ₀, φU₀, classificationVertexMap_of_mem label hv]
  have hnonneg : ∀ j : Fin k, 0 ≤ simplicialMap K (V ∪ Poly) φ₀ x j.succ := by
    intro j
    rw [simplicialMap_def]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (baryCoordComplex_nonneg K x v) ?_
    by_cases hvV : v ∈ V
    · simp only [φ₀, classificationVertexMap_of_mem label hvV, oneHotVec_apply]
      split_ifs <;> norm_num
    · simp only [φ₀, classificationVertexMap_of_notMem label hvV, oneHotVec_apply]
      split_ifs <;> norm_num
  have hsum1 : ∑ j : Fin k, simplicialMap K (V ∪ Poly) φ₀ x j.succ = 1 := by
    have htot : ∑ h : Fin (k + 1), simplicialMap K (V ∪ Poly) φ₀ x h = 1 := by
      rw [simplicialMap_def]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ V ∪ Poly,
          ∑ h : Fin (k + 1), baryCoordComplex K x v * φ₀ v h = baryCoordComplex K x v := by
        intro v _
        rw [← Finset.mul_sum]
        have hv1 : ∑ h : Fin (k + 1), φ₀ v h = 1 := by
          by_cases hvV : v ∈ V
          · simp [φ₀, classificationVertexMap_of_mem label hvV]
          · simp [φ₀, classificationVertexMap_of_notMem label hvV]
        rw [hv1, mul_one]
      rw [Finset.sum_congr rfl hinner]
      exact sum_baryCoordComplex_eq_one hKVPoly hx
    rw [Fin.sum_univ_succ, h0, zero_add] at htot
    exact htot
  have hex_pos : ∃ j₀ : Fin k, 0 < simplicialMap K (V ∪ Poly) φ₀ x j₀.succ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin k, simplicialMap K (V ∪ Poly) φ₀ x j.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hnonneg j)
    linarith
  rw [smnnPhiU_def, argmaxSet_softmax]
  ext j
  simp only [argmaxSet_iff, hsucc]
  refine ⟨fun hj h ↦ ?_, fun hj h ↦ hj h.succ⟩
  cases h using Fin.cases with
  | zero =>
    obtain ⟨j₀, hj₀⟩ := hex_pos
    rw [h0]
    exact hj₀.le.trans (hj j₀)
  | succ i =>
    exact hj i

/-- **Lemma 2 (`Consistence`, subcomplex form, Section 3)**: When $U = V$ and the Delaunay complex
`K_V` of $V$ is a subcomplex of the extended complex `K_VP` on $V \cup P$ (`K_V ≤ K_VP`), the
predicted maximizing labels of $\varphi_U(x)$ and $\varphi(x)$ agree for every $x \in |K_V|$. -/
theorem consistence_argmax_eq_of_le [NeZero k]
    (K_V K_VP : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (hinj : Function.Injective ω)
    (hKV_vert : K_V.vertices ⊆ Set.range ω)
    (hsub : K_V ≤ K_VP)
    (Poly : Finset (Euc n)) (label : Euc n → Fin k)
    {x : Euc n} (hx : x ∈ K_V.space) :
    argmaxSet (smnnPhiU K_V R ω
      (smnnWeightMatrix ω (fun u ↦ oneHotVec (label u))) x) =
    {j : Fin k | j.succ ∈ argmaxSet (fun h : Fin (k + 1) ↦
      simplicialMap K_VP (Finset.univ.image ω ∪ Poly)
        (classificationVertexMap (Finset.univ.image ω) label) x h)} := by
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hσ_VP : σ ∈ K_VP.faces := hsub hσ
  have hbary : baryCoordComplex K_VP x = baryCoordComplex K_V x := by
    rw [baryCoordComplex_eq_baryCoordFace hσ_VP hxσ, baryCoordComplex_eq_baryCoordFace hσ hxσ]
  have hmap : simplicialMap K_VP (Finset.univ.image ω ∪ Poly)
      (classificationVertexMap (Finset.univ.image ω) label) x =
      simplicialMap K_V (Finset.univ.image ω ∪ Poly)
        (classificationVertexMap (Finset.univ.image ω) label) x := by
    simp only [simplicialMap_def, hbary]
  simp_rw [hmap]
  exact consistence_argmax_eq K_V R ω hinj hKV_vert Poly label hx

/-- **Repaired Lemma 3 (`\label{lemma:smnn-optimo}`, Section 3)**: Let $U \subseteq V$ with
complexes $K_U$ on $U$ and $K_{V \cup P}$ on $V \cup \mathrm{Poly}$ such that
$|K_U| \subseteq |K_{V \cup P}|$. Whenever every face $\sigma \in K_U$ is either a face of
$K_{V \cup P}$ or monochromatic with every intersecting face $\tau \in K_{V \cup P}$ contained in
$V$ and carrying the same label (`hlocal`), we have
$\arg\max \varphi_U(x) = \arg\max \varphi(x)$ for all $x \in |K_U|$. -/
theorem optimum_subcomplex_argmax_eq [NeZero k]
    (K_U K_VP : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ωU : Fin m → Euc n) (hinj : Function.Injective ωU)
    (hKU_vert : K_U.vertices ⊆ Set.range ωU)
    (V Poly : Finset (Euc n))
    (hUV : (Finset.univ.image ωU : Set (Euc n)) ⊆ V)
    (hKVP_vert : K_VP.vertices ⊆ (V ∪ Poly : Set (Euc n)))
    (hsub_space : K_U.space ⊆ K_VP.space)
    (label : Euc n → Fin k)
    (hlocal : ∀ σ ∈ K_U.faces,
      σ ∈ K_VP.faces ∨
        ∃ c : Fin k, (∀ u ∈ σ, label u = c) ∧
          ∀ τ ∈ K_VP.faces,
            (convexHull ℝ (τ : Set (Euc n)) ∩ convexHull ℝ (σ : Set (Euc n))).Nonempty →
              τ ⊆ V ∧ ∀ v ∈ τ, label v = c)
    {x : Euc n} (hx : x ∈ K_U.space) :
    argmaxSet (smnnPhiU K_U R ωU
      (smnnWeightMatrix ωU (fun u ↦ oneHotVec (label u))) x) =
    {j : Fin k | j.succ ∈ argmaxSet (fun h : Fin (k + 1) ↦
      simplicialMap K_VP (V ∪ Poly) (classificationVertexMap V label) x h)} := by
  set U := Finset.univ.image ωU
  set φ₀ := classificationVertexMap V label
  set φU₀ : Euc n → Euc k := fun u ↦ oneHotVec (label u)
  have hKU_U : K_U.vertices ⊆ (U : Set (Euc n)) := by
    simpa [U, Finset.coe_image] using hKU_vert
  have hUV_fin : U ⊆ V := Finset.coe_subset.mp (by simpa [U] using hUV)
  have hKVP_fin : K_VP.vertices ⊆ ((V ∪ Poly : Finset (Euc n)) : Set (Euc n)) := by
    simpa [Finset.coe_union] using hKVP_vert
  obtain ⟨hagree_zero, hagree_succ⟩ :
      simplicialMap K_VP (V ∪ Poly) φ₀ x 0 = 0 ∧
      ∀ j : Fin k,
        simplicialMap K_VP (V ∪ Poly) φ₀ x j.succ = simplicialMap K_U U φU₀ x j := by
    obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hσU : σ ⊆ U := fun u hu ↦
      hKU_U (K_U.down_closed hσ (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u))
    rcases hlocal σ hσ with hσ_VP | ⟨c, hσ_lab, hτ_lab⟩
    · have hσV : ∀ v ∈ σ, v ∈ V := fun v hv ↦ hUV_fin (hσU hv)
      rw [simplicialMap_eq_sum_face hKVP_fin φ₀ hσ_VP hxσ,
        simplicialMap_eq_sum_face hKU_U φU₀ hσ hxσ]
      refine ⟨?_, fun j ↦ ?_⟩
      · simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        simp [φ₀, classificationVertexMap_of_mem label (hσV v hv), eq_comm, Fin.succ_ne_zero]
      · simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [φ₀, φU₀, classificationVertexMap_of_mem label (hσV v hv)]
    · obtain ⟨τ, hτ, hxτ⟩ := SimplicialComplex.mem_space_iff.mp (hsub_space hx)
      obtain ⟨hτV, hτ_lab'⟩ := hτ_lab τ hτ ⟨x, hxτ, hxσ⟩
      have hVP_eq : simplicialMap K_VP (V ∪ Poly) φ₀ x = oneHotVec c.succ := by
        rw [simplicialMap_eq_sum_face hKVP_fin φ₀ hτ hxτ]
        have hterm : ∑ v ∈ τ, baryCoordFace τ (K_VP.indep hτ) hxτ v • φ₀ v =
            ∑ v ∈ τ, baryCoordFace τ (K_VP.indep hτ) hxτ v • oneHotVec c.succ :=
          Finset.sum_congr rfl fun v hv ↦ by
            simp [φ₀, classificationVertexMap_of_mem label (hτV hv), hτ_lab' v hv]
        rw [hterm, ← Finset.sum_smul, sum_baryCoordFace_eq_one (K_VP.indep hτ) hxτ, one_smul]
      have hU_eq : simplicialMap K_U U φU₀ x = oneHotVec c := by
        rw [simplicialMap_eq_sum_face hKU_U φU₀ hσ hxσ]
        have hterm : ∑ u ∈ σ, baryCoordFace σ (K_U.indep hσ) hxσ u • φU₀ u =
            ∑ u ∈ σ, baryCoordFace σ (K_U.indep hσ) hxσ u • oneHotVec c :=
          Finset.sum_congr rfl fun u hu ↦ by simp [φU₀, hσ_lab u hu]
        rw [hterm, ← Finset.sum_smul, sum_baryCoordFace_eq_one (K_U.indep hσ) hxσ, one_smul]
      rw [hVP_eq, hU_eq]
      refine ⟨by simp, fun j ↦ by simp⟩
  have hnonneg : ∀ j : Fin k, 0 ≤ simplicialMap K_VP (V ∪ Poly) φ₀ x j.succ := by
    intro j
    rw [hagree_succ j, simplicialMap_def]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (baryCoordComplex_nonneg K_U x v) ?_
    simp only [φU₀, oneHotVec_apply]
    split_ifs <;> norm_num
  have hsum1 : ∑ j : Fin k, simplicialMap K_VP (V ∪ Poly) φ₀ x j.succ = 1 := by
    simp_rw [hagree_succ, simplicialMap_def, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ v ∈ U,
        ∑ j : Fin k, baryCoordComplex K_U x v * φU₀ v j = baryCoordComplex K_U x v := by
      intro v _
      rw [← Finset.mul_sum]
      simp [φU₀]
    rw [Finset.sum_congr rfl hinner]
    exact sum_baryCoordComplex_eq_one hKU_U hx
  have hex_pos : ∃ j₀ : Fin k, 0 < simplicialMap K_VP (V ∪ Poly) φ₀ x j₀.succ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin k, simplicialMap K_VP (V ∪ Poly) φ₀ x j.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hnonneg j)
    linarith
  have hsucc : ∀ j : Fin k,
      ((smnnWeightMatrix ωU φU₀).mulVec (smnnExtFeatureVec K_U R ωU x)) j =
        simplicialMap K_VP (V ∪ Poly) φ₀ x j.succ := by
    intro j
    have hfeat : smnnExtFeatureVec K_U R ωU x = smnnFeatureVec K_U ωU x := by
      ext t
      exact congr_fun (extBaryCoord_eq_of_mem_space K_U R hx) (ωU t)
    rw [hfeat]
    have heval := congr_arg (fun y : Euc k ↦ y j)
      (smnnEval_eq_simplicialMap K_U ωU hinj φU₀ x)
    simp only [smnnEval_apply] at heval
    rw [heval, hagree_succ j]
  rw [smnnPhiU_def, argmaxSet_softmax]
  ext j
  simp only [argmaxSet_iff, hsucc]
  refine ⟨fun hj h ↦ ?_, fun hj h ↦ hj h.succ⟩
  cases h using Fin.cases with
  | zero =>
    obtain ⟨j₀, hj₀⟩ := hex_pos
    rw [hagree_zero]
    exact hj₀.le.trans (hj j₀)
  | succ i =>
    exact hj i

/-- **Theorem 1 (`\label{th:1}`, instantiated on $\varphi_U$ and $\xi_U$)**:
for any point $v \in \mathbb{R}^n$ with one-hot label `oneHotVec (label v)`, the partial
derivative of the categorical cross-entropy loss with respect to weight entry $p_j^t$ is
`(smnnPhiU K R ω P v j - oneHotVec (label v) j) * smnnExtFeatureVec K R ω v t`. -/
theorem hasDerivAt_smnnLoss_smnnPhiU [NeZero k] (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (P : Matrix (Fin k) (Fin m) ℝ) (label : Euc n → Fin k)
    (v : Euc n) (j : Fin k) (t : Fin m) :
    HasDerivAt
      (fun r ↦ smnnLoss (P + Matrix.single j t r)
        (smnnExtFeatureVec K R ω v) (oneHotVec (label v)))
      ((smnnPhiU K R ω P v j - oneHotVec (label v) j) * smnnExtFeatureVec K R ω v t) 0 := by
  have hy : ∑ h : Fin k, (oneHotVec (label v) : Fin k → ℝ) h = 1 := by
    simp
  simpa only [smnnPhiU_def] using
    hasDerivAt_smnnLoss_entry P (smnnExtFeatureVec K R ω v) hy j t

end ClassifierAndConsistency

end Papers.arxiv_2306_00010
