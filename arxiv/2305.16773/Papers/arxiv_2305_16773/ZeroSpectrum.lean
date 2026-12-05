module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Compression
public import PaperLib.LinearAlgebra.Eigenspace.Defective

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Zero Eigenvalue and Spectral Multiplicity of the In/Out Laplacians

Kernel characterizations (oriented weighted mean and maximum principle on unique sources and sinks),
non-defective zero eigenvalue, algebraic and geometric multiplicity of the eigenvalue `0` of `L⁺`
and `L⁻` in terms of the number of source and sink SCCs, and the characterization of unique
directed components via simple zero eigenvalues (`arXiv:2305.16773v1`, Section 3.3:
`\label{lem:phi_in_ker}`, and Corollary `\ref{cor:one_dir_comp}`).
-/

public section

namespace Papers.arxiv_2305_16773

namespace WeightedDigraph

open Finset Relation

section KernelCharacterization

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Kernel membership for `L⁺` expressed as vanishing weighted oriented differences at every
vertex (`\label{lem:phi_in_ker}` (i)). -/
theorem mem_ker_lapIn_iff_sum_sub_eq_zero [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.lapIn ↔
      ∀ v : V, ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * (φ v - φ (G.graph.src a)) = 0 := by
  rw [LinearMap.mem_ker, WeightedL2.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [WeightedL2.zero_apply, prop_lapIn_exp]
  have hm : ((G.mV v : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (G.mV_pos v).ne')
  rw [mul_eq_zero, or_iff_right hm]
  simp_rw [mul_comm (φ v - φ (G.graph.src _)) (G.mA _ : ℂ)]

/-- Lemma `lem:phi_in_ker` (i) for `L⁺`: `φ ∈ ker(L⁺)` iff at every vertex `v ∈ V₊` with incoming
arcs, `φ(v)` equals the incoming arc-weight average of `φ(∂₋ a)`. -/
theorem mem_ker_lapIn_iff [DecidableEq V] (G : WeightedDigraph V A) (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.lapIn ↔
      ∀ v ∈ G.inVertices,
        φ v = ((G.arcMeasure (G.graph.inEdges v) : ℂ)⁻¹) *
          ∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
  rw [G.mem_ker_lapIn_iff_sum_sub_eq_zero]
  constructor
  · intro h v hv
    have hm : (G.arcMeasure (G.graph.inEdges v) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((G.arcMeasure_inEdges_pos_iff v).mpr hv).ne'
    have hsum := h v
    have hsplit :
        ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * (φ v - φ (G.graph.src a)) =
          (G.arcMeasure (G.graph.inEdges v) : ℂ) * φ v -
            ∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm (G.mA _ : ℂ) (φ (G.graph.src _))]
      rw [arcMeasure_def, Complex.ofReal_sum]
    rw [hsplit, sub_eq_zero] at hsum
    exact eq_inv_mul_iff_mul_eq₀ hm |>.mpr hsum
  · intro h v
    by_cases hv : v ∈ G.inVertices
    · have hm : (G.arcMeasure (G.graph.inEdges v) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr ((G.arcMeasure_inEdges_pos_iff v).mpr hv).ne'
      have heq := (eq_inv_mul_iff_mul_eq₀ hm).mp (h v hv)
      have hsplit :
          ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * (φ v - φ (G.graph.src a)) =
            (G.arcMeasure (G.graph.inEdges v) : ℂ) * φ v -
              ∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm (G.mA _ : ℂ) (φ (G.graph.src _))]
        rw [arcMeasure_def, Complex.ofReal_sum]
      rw [hsplit, heq, sub_self]
    · have hempty : G.graph.inEdges v = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro a ha
        exact hv (mem_inVertices.mpr ⟨a, (G.graph.mem_inEdges v a).mp ha⟩)
      simp [hempty]

private lemma mem_ker_lapOut_iff_reverse_mem_ker_lapIn (G : WeightedDigraph V A)
    (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.lapOut ↔ G.reverseVertexEquiv φ ∈ LinearMap.ker G.reverse.lapIn := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have hcomp := congrArg (fun f : G.vertexSpace →ₗ[ℂ] G.reverse.vertexSpace ↦ f φ)
    G.lapIn_reverse_comp
  simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe] at hcomp
  rw [hcomp]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ G.reverseVertexEquiv.injective (by simpa using h)⟩

/-- Kernel membership for `L⁻` expressed as vanishing weighted oriented differences at every
vertex (`\label{lem:phi_in_ker}` (i)). -/
theorem mem_ker_lapOut_iff_sum_sub_eq_zero [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.lapOut ↔
      ∀ v : V, ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * (φ v - φ (G.graph.tgt a)) = 0 := by
  rw [G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn, G.reverse.mem_ker_lapIn_iff_sum_sub_eq_zero]
  simp only [inEdges_reverse, reverse_mA, reverseVertexEquiv_apply, reverse_src]

/-- Lemma `lem:phi_in_ker` (i) for `L⁻`: `φ ∈ ker(L⁻)` iff at every vertex `v ∈ V₋` with outgoing
arcs, `φ(v)` equals the outgoing arc-weight average of `φ(∂₊ a)`. -/
theorem mem_ker_lapOut_iff [DecidableEq V] (G : WeightedDigraph V A) (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.lapOut ↔
      ∀ v ∈ G.outVertices,
        φ v = ((G.arcMeasure (G.graph.outEdges v) : ℂ)⁻¹) *
          ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ) := by
  rw [G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn, G.reverse.mem_ker_lapIn_iff]
  simp only [inVertices_reverse, arcMeasure_reverse, inEdges_reverse, reverseVertexEquiv_apply,
    reverse_src, reverse_mA]

end KernelCharacterization

section MaximumPrinciple

variable {V A : Type*} [Fintype V] [Fintype A]

private lemma two_re_conj_mul_sub_norm_sub_sq (z w : ℂ) :
    2 * (starRingEnd ℂ z * (z - w)).re - ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_conj_mul_sub_nonneg {z w : ℂ} (h : ‖w‖ ≤ ‖z‖) :
    0 ≤ (starRingEnd ℂ z * (z - w)).re := by
  have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h 2
  linarith [two_re_conj_mul_sub_norm_sub_sq z w, sq_nonneg ‖z - w‖]

private lemma eq_of_norm_le_of_re_conj_mul_sub_eq_zero {z w : ℂ} (h : ‖w‖ ≤ ‖z‖)
    (hre : (starRingEnd ℂ z * (z - w)).re = 0) : z = w := by
  have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h 2
  have hsub : ‖z - w‖ ^ 2 ≤ 0 := by
    linarith [two_re_conj_mul_sub_norm_sub_sq z w]
  have hzero : ‖z - w‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsub (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- If `φ ∈ ker(L⁺)` attains a global maximum modulus at `v` and `(u, v)` is an arc, then
`φ u = φ v`. -/
theorem eq_of_adj_of_norm_max_mem_ker_lapIn (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapIn)
    {u v : V} (hmax : ∀ x : V, ‖φ x‖ ≤ ‖φ v‖) (hadj : G.adjDigraph.Adj u v) :
    φ u = φ v := by
  classical
  have hsum := (G.mem_ker_lapIn_iff_sum_sub_eq_zero φ).mp hφ v
  have hmul := congrArg (fun z : ℂ ↦ (starRingEnd ℂ (φ v) * z).re) hsum
  simp only [Finset.mul_sum, Complex.re_sum, mul_zero, Complex.zero_re] at hmul
  have hre : ∀ a ∈ G.graph.inEdges v,
      (starRingEnd ℂ (φ v) * ((G.mA a : ℂ) * (φ v - φ (G.graph.src a)))).re =
        G.mA a * (starRingEnd ℂ (φ v) * (φ v - φ (G.graph.src a))).re := fun a _ ↦ by
    have : starRingEnd ℂ (φ v) * ((G.mA a : ℂ) * (φ v - φ (G.graph.src a))) =
        (G.mA a : ℂ) * (starRingEnd ℂ (φ v) * (φ v - φ (G.graph.src a))) := by ring
    rw [this, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hre] at hmul
  have hnonneg : ∀ a ∈ G.graph.inEdges v,
      0 ≤ G.mA a * (starRingEnd ℂ (φ v) * (φ v - φ (G.graph.src a))).re := fun a _ ↦
    mul_nonneg (G.mA_pos a).le (re_conj_mul_sub_nonneg (hmax (G.graph.src a)))
  obtain ⟨a₀, ha₀_src, ha₀_tgt⟩ := (G.adjDigraph_adj u v).mp hadj
  have ha₀_mem : a₀ ∈ G.graph.inEdges v := (G.graph.mem_inEdges v a₀).mpr ha₀_tgt
  have ha₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmul a₀ ha₀_mem
  rw [ha₀_src] at ha₀_zero
  rcases mul_eq_zero.mp ha₀_zero with hm0 | hre0
  · exact ((G.mA_pos a₀).ne' hm0).elim
  · exact (eq_of_norm_le_of_re_conj_mul_sub_eq_zero (hmax u) hre0).symm

/-- If `φ ∈ ker(L⁺)` attains a global maximum modulus at `v` and `u ⇝ v`, then `φ u = φ v`. -/
theorem eq_of_reaches_of_norm_max_mem_ker_lapIn (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapIn)
    {u v : V} (hmax : ∀ x : V, ‖φ x‖ ≤ ‖φ v‖) (hreach : G.Reaches u v) :
    φ u = φ v := by
  rw [reaches_iff] at hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab _ ih =>
    have hmaxb : ∀ x : V, ‖φ x‖ ≤ ‖φ b‖ := fun x ↦ by rw [ih]; exact hmax x
    exact (G.eq_of_adj_of_norm_max_mem_ker_lapIn hφ hmaxb hab).trans ih

/-- If `φ ∈ ker(L⁻)` attains a global maximum modulus at `v` and `(v, u)` is an arc, then
`φ u = φ v`. -/
theorem eq_of_adj_of_norm_max_mem_ker_lapOut (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapOut)
    {u v : V} (hmax : ∀ x : V, ‖φ x‖ ≤ ‖φ v‖) (hadj : G.adjDigraph.Adj v u) :
    φ u = φ v := by
  have hker := (G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn φ).mp hφ
  have hadj' : G.reverse.adjDigraph.Adj u v := by
    rwa [adjDigraph_reverse, Digraph.reverse_adj]
  simpa using G.reverse.eq_of_adj_of_norm_max_mem_ker_lapIn hker
    (fun x ↦ by simpa using hmax x) hadj'

/-- If `φ ∈ ker(L⁻)` attains a global maximum modulus at `v` and `v ⇝ u`, then `φ u = φ v`. -/
theorem eq_of_reaches_of_norm_max_mem_ker_lapOut (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapOut)
    {u v : V} (hmax : ∀ x : V, ‖φ x‖ ≤ ‖φ v‖) (hreach : G.Reaches v u) :
    φ u = φ v := by
  have hker := (G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn φ).mp hφ
  have hreach' : G.reverse.Reaches u v := reaches_reverse_iff.mpr hreach
  simpa using G.reverse.eq_of_reaches_of_norm_max_mem_ker_lapIn hker
    (fun x ↦ by simpa using hmax x) hreach'

/-- Every function `φ ∈ ker(L⁺)` on a finite nonempty digraph attains its global maximum modulus on
some source SCC `F`. -/
theorem exists_max_norm_on_source_of_mem_ker_lapIn [Nonempty V] (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapIn) :
    ∃ F : Set V, G.IsSourceSCC F ∧ ∃ f ∈ F, ∀ v : V, ‖φ v‖ ≤ ‖φ f‖ := by
  obtain ⟨vM, _, hvM⟩ := Finset.univ.exists_max_image (fun v : V ↦ ‖φ v‖) Finset.univ_nonempty
  obtain ⟨F, hF, f, hf, hreach⟩ := G.exists_source_reaches_vertex vM
  have heq := G.eq_of_reaches_of_norm_max_mem_ker_lapIn hφ (fun x ↦ hvM x (Finset.mem_univ x))
    hreach
  exact ⟨F, hF, f, hf, fun v ↦ by rw [heq]; exact hvM v (Finset.mem_univ v)⟩

/-- Every function `φ ∈ ker(L⁻)` on a finite nonempty digraph attains its global maximum modulus on
some sink SCC `S`. -/
theorem exists_max_norm_on_sink_of_mem_ker_lapOut [Nonempty V] (G : WeightedDigraph V A)
    {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapOut) :
    ∃ S : Set V, G.IsSinkSCC S ∧ ∃ s ∈ S, ∀ v : V, ‖φ v‖ ≤ ‖φ s‖ := by
  have hker := (G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn φ).mp hφ
  obtain ⟨S, hS, s, hs, hmax⟩ := G.reverse.exists_max_norm_on_source_of_mem_ker_lapIn hker
  exact ⟨S, isSourceSCC_reverse_iff.mp hS, s, hs, fun v ↦ by simpa using hmax v⟩

/-- Every `φ ∈ ker(L⁺)` is constant on every source SCC `F` of `G`. -/
theorem const_on_source_of_mem_ker_lapIn (G : WeightedDigraph V A)
    {F : Set V} (hF : G.IsSourceSCC F) {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapIn) :
    ∃ c : ℂ, ∀ v ∈ F, φ v = c := by
  classical
  let φF : (G.induce F).vertexSpace :=
    (G.induceVertexEquiv F).symm (WeightedL2.restrict G.mV G.mV_pos F φ)
  have hker : φF ∈ LinearMap.ker (G.induce F).lapIn := by
    rw [LinearMap.mem_ker]
    ext v
    rw [WeightedL2.zero_apply, G.lapIn_restrict_of_closed_in F (isSourceSCC_iff.mp hF).2 φ v,
      LinearMap.mem_ker.mp hφ, WeightedL2.zero_apply]
  obtain ⟨f₀, hf₀⟩ := hF.nonempty
  have : Nonempty F := ⟨⟨f₀, hf₀⟩⟩
  obtain ⟨vM, _, hvM⟩ := Finset.univ.exists_max_image (fun v : F ↦ ‖φF v‖) Finset.univ_nonempty
  obtain ⟨C, rfl⟩ := (isSourceSCC_iff.mp hF).1
  have hsc : (G.induce C.carrier).IsStronglyConnected := G.scc_isStronglyConnected_induce C
  refine ⟨φF vM, fun v hv ↦ ?_⟩
  have hreach : (G.induce C.carrier).Reaches ⟨v, hv⟩ vM :=
    (isStronglyConnected_iff_forall_reaches.mp hsc) ⟨v, hv⟩ vM
  have heq := (G.induce C.carrier).eq_of_reaches_of_norm_max_mem_ker_lapIn hker
    (fun x ↦ hvM x (Finset.mem_univ x)) hreach
  simpa [φF] using heq

/-- Every `φ ∈ ker(L⁻)` is constant on every sink SCC `S` of `G`. -/
theorem const_on_sink_of_mem_ker_lapOut (G : WeightedDigraph V A)
    {S : Set V} (hS : G.IsSinkSCC S) {φ : G.vertexSpace} (hφ : φ ∈ LinearMap.ker G.lapOut) :
    ∃ c : ℂ, ∀ v ∈ S, φ v = c := by
  have hker := (G.mem_ker_lapOut_iff_reverse_mem_ker_lapIn φ).mp hφ
  obtain ⟨c, hc⟩ := G.reverse.const_on_source_of_mem_ker_lapIn (isSourceSCC_reverse_iff.mpr hS) hker
  exact ⟨c, fun v hv ↦ by simpa using hc v hv⟩

/-- Lemma `lem:phi_in_ker` (ii) for `L⁺`: if `G` has a unique
source `F` and `φ ∈ ker(L⁺)`, then `φ` is constant on `F` and attains its global maximum modulus
on `F`. -/
theorem lem_phi_in_ker_max_lapIn (G : WeightedDigraph V A)
    (huniq : ∃! F : Set V, G.IsSourceSCC F) {φ : G.vertexSpace}
    (hφ : φ ∈ LinearMap.ker G.lapIn) {F : Set V} (hF : G.IsSourceSCC F) :
    (∃ c : ℂ, ∀ v ∈ F, φ v = c) ∧ ∃ f ∈ F, ∀ v : V, ‖φ v‖ ≤ ‖φ f‖ := by
  obtain ⟨f₀, _⟩ := hF.nonempty
  have : Nonempty V := ⟨f₀⟩
  obtain ⟨F', hF', f, hf, hmax⟩ := G.exists_max_norm_on_source_of_mem_ker_lapIn hφ
  obtain ⟨_, _, hall⟩ := huniq
  have hEq : F' = F := (hall F' hF').trans (hall F hF).symm
  subst hEq
  exact ⟨G.const_on_source_of_mem_ker_lapIn hF' hφ, f, hf, hmax⟩

/-- Lemma `lem:phi_in_ker` (ii) for `L⁻`: if `G` has a unique sink
`S` and `φ ∈ ker(L⁻)`, then `φ` is constant on `S` and attains its global maximum modulus on
`S`. -/
theorem lem_phi_in_ker_max_lapOut (G : WeightedDigraph V A)
    (huniq : ∃! S : Set V, G.IsSinkSCC S) {φ : G.vertexSpace}
    (hφ : φ ∈ LinearMap.ker G.lapOut) {S : Set V} (hS : G.IsSinkSCC S) :
    (∃ c : ℂ, ∀ v ∈ S, φ v = c) ∧ ∃ s ∈ S, ∀ v : V, ‖φ v‖ ≤ ‖φ s‖ := by
  obtain ⟨s₀, _⟩ := hS.nonempty
  have : Nonempty V := ⟨s₀⟩
  obtain ⟨S', hS', s, hs, hmax⟩ := G.exists_max_norm_on_sink_of_mem_ker_lapOut hφ
  obtain ⟨_, _, hall⟩ := huniq
  have hEq : S' = S := (hall S' hS').trans (hall S hS).symm
  subst hEq
  exact ⟨G.const_on_sink_of_mem_ker_lapOut hS' hφ, s, hs, hmax⟩

end MaximumPrinciple

section ZeroSpectrumAndMultiplicity

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Minimum-principle obstruction to a length-2 Jordan chain at `0`: `1` is not in the range of
`L⁺` on any finite nonempty weighted digraph. -/
theorem not_exists_lapIn_eq_const_one [Nonempty V] (G : WeightedDigraph V A) :
    ¬ ∃ φ : G.vertexSpace, G.lapIn φ = WeightedL2.const 1 := by
  classical
  rintro ⟨φ, hφ⟩
  obtain ⟨vm, _, hvm⟩ :=
    Finset.univ.exists_min_image (fun v : V ↦ (φ v).re) Finset.univ_nonempty
  have hval : G.lapIn φ vm = 1 := by rw [hφ, WeightedL2.const_apply]
  rw [prop_lapIn_exp] at hval
  have hmV : (G.mV vm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.mV_pos vm).ne'
  have hmul : ∑ a ∈ G.graph.inEdges vm, (φ vm - φ (G.graph.src a)) * (G.mA a : ℂ) =
      (G.mV vm : ℂ) := by
    have := congrArg (fun z : ℂ ↦ (G.mV vm : ℂ) * z) hval
    simpa [← mul_assoc, mul_inv_cancel₀ hmV] using this
  have hre := congrArg Complex.re hmul
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_re] at hre
  have hle : ∑ a ∈ G.graph.inEdges vm, ((φ vm).re - (φ (G.graph.src a)).re) * G.mA a ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hvm (G.graph.src a) (Finset.mem_univ _)))
        (G.mA_pos a).le
  linarith [G.mV_pos vm]

/-- `0` is never a defective eigenvalue of `L⁺` on any finite weighted digraph. -/
theorem not_isDefectiveEigenvalue_zero_lapIn (G : WeightedDigraph V A) :
    ¬ Module.End.IsDefectiveEigenvalue G.lapIn 0 := by
  rw [Module.End.isDefectiveEigenvalue_iff_exists_jordanChain_two]
  rintro ⟨h, hne, hsq⟩
  simp only [zero_smul, sub_zero, sq, mul_apply_eq_comp] at hne hsq
  let φ : G.vertexSpace := G.lapIn h
  have hker : φ ∈ LinearMap.ker G.lapIn := LinearMap.mem_ker.mpr hsq
  have hφ_ne : φ ≠ 0 := hne
  have hex : ∃ v₀ : V, φ v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ_ne (WeightedL2.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨F, hF, f, hf, hmax⟩ := G.exists_max_norm_on_source_of_mem_ker_lapIn hker
  have hf_ne : φ f ≠ 0 := fun hf0 ↦ hv₀ (norm_eq_zero.mp (le_antisymm
    (by simpa [hf0] using hmax v₀) (norm_nonneg _)))
  obtain ⟨c, hc⟩ := G.const_on_source_of_mem_ker_lapIn hF hker
  have hc_ne : c ≠ 0 := by rwa [← hc f hf]
  classical
  let hFvec : (G.induce F).vertexSpace :=
    c⁻¹ • (G.induceVertexEquiv F).symm (WeightedL2.restrict G.mV G.mV_pos F h)
  have : Nonempty F := ⟨⟨f, hf⟩⟩
  refine (G.induce F).not_exists_lapIn_eq_const_one ⟨hFvec, ?_⟩
  ext v
  rw [map_smul, WeightedL2.smul_apply, G.lapIn_restrict_of_closed_in F (isSourceSCC_iff.mp hF).2,
    WeightedL2.const_apply]
  change c⁻¹ * φ v.1 = 1
  rw [hc v.1 v.2, inv_mul_cancel₀ hc_ne]

/-- `0` is never a defective eigenvalue of `L⁻` on any finite weighted digraph. -/
theorem not_isDefectiveEigenvalue_zero_lapOut (G : WeightedDigraph V A) :
    ¬ Module.End.IsDefectiveEigenvalue G.lapOut 0 := by
  have hconj : G.reverseVertexEquiv.toLinearEquiv.conj G.lapOut = G.reverse.lapIn := by
    ext φ v
    have hcomp := congrArg (fun f : G.vertexSpace →ₗ[ℂ] G.reverse.vertexSpace ↦
      (f (G.reverseVertexEquiv.symm φ)) v) G.lapIn_reverse_comp
    simpa [LinearEquiv.conj_apply] using hcomp.symm
  rw [← Module.End.isDefectiveEigenvalue_conj G.reverseVertexEquiv.toLinearEquiv G.lapOut 0,
    hconj]
  exact G.reverse.not_isDefectiveEigenvalue_zero_lapIn

/-- Under a unique source, `ker(L⁺)` is the 1-dimensional span of the constant function `1`. -/
theorem ker_lapIn_eq_span_const_of_existsUnique_source (G : WeightedDigraph V A)
    (huniq : ∃! F : Set V, G.IsSourceSCC F) :
    LinearMap.ker G.lapIn = Submodule.span ℂ {WeightedL2.const 1} := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    have hφ0 : G.lapIn φ = 0 := LinearMap.mem_ker.mp hφ
    have ⟨F, hF, _⟩ := huniq
    obtain ⟨⟨c, hc⟩, _⟩ := G.lem_phi_in_ker_max_lapIn huniq hφ hF
    let ψ : G.vertexSpace := φ - WeightedL2.const c
    have hψ : ψ ∈ LinearMap.ker G.lapIn := by
      rw [LinearMap.mem_ker, map_sub, hφ0, lapIn_const, sub_zero]
    obtain ⟨_, f, hf, hmax⟩ := G.lem_phi_in_ker_max_lapIn huniq hψ hF
    have hψf : ψ f = 0 := by simp [ψ, hc f hf]
    have hψ0 : ψ = 0 := WeightedL2.ext fun v ↦
      norm_eq_zero.mp (le_antisymm (by simpa [hψf] using hmax v) (norm_nonneg _))
    have hφeq : φ = c • WeightedL2.const 1 := WeightedL2.ext fun v ↦ by
      have hv := congrArg (fun g : G.vertexSpace ↦ g v) hψ0
      simp only [ψ, WeightedL2.sub_apply, WeightedL2.const_apply, WeightedL2.zero_apply,
        sub_eq_zero] at hv
      simp [hv]
    rw [hφeq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, lapIn_const]

/-- If `G` has a unique source, then `0` is a simple eigenvalue of `L⁺`. -/
theorem isSimpleEigenvalue_zero_lapIn_of_existsUnique_source (G : WeightedDigraph V A)
    (huniq : ∃! F : Set V, G.IsSourceSCC F) :
    Module.End.IsSimpleEigenvalue G.lapIn 0 := by
  have ⟨F, hF, _⟩ := huniq
  obtain ⟨f₀, _⟩ := hF.nonempty
  have h1ne : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun g : G.vertexSpace ↦ g f₀) h
    simp at hv
  have hfin : Module.finrank ℂ (Module.End.eigenspace G.lapIn 0) = 1 := by
    rw [Module.End.eigenspace_zero, G.ker_lapIn_eq_span_const_of_existsUnique_source huniq,
      finrank_span_singleton h1ne]
  have hnot : ¬ Module.End.IsDefectiveEigenvalue G.lapIn 0 :=
    G.not_isDefectiveEigenvalue_zero_lapIn
  rw [Module.End.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly] at hnot
  rw [Module.End.isSimpleEigenvalue_iff]
  exact le_antisymm (le_of_not_gt (by rwa [hfin] at hnot))
    (by
      rw [← hfin]
      exact Module.End.finrank_eigenspace_le_rootMultiplicity_charpoly G.lapIn 0)

private theorem isSimpleEigenvalue_zero_lapIn_of_isStronglyConnected [Nonempty V]
    (G : WeightedDigraph V A) (hsc : G.IsStronglyConnected) :
    Module.End.IsSimpleEigenvalue G.lapIn 0 := by
  apply G.isSimpleEigenvalue_zero_lapIn_of_existsUnique_source
  obtain ⟨C, hC, huniqC⟩ := (G.isStronglyConnected_iff_unique_scc).mp hsc
  have hsrc : G.IsSourceSCC Set.univ := isSourceSCC_iff.mpr ⟨⟨C, hC⟩, fun _ _ ↦ Set.mem_univ _⟩
  refine ⟨Set.univ, hsrc, fun F hF ↦ ?_⟩
  obtain ⟨⟨C', rfl⟩, _⟩ := isSourceSCC_iff.mp hF
  have hsub : Subsingleton G.SCC := (G.isStronglyConnected_iff_subsingleton_scc).mp hsc
  rw [Subsingleton.elim C' C, hC]

/-- The compression of `L⁺` to the complement of all source SCCs is invertible (`0` is not in its
spectrum). -/
theorem not_zero_mem_spectrum_compress_compl_sourceUnion (G : WeightedDigraph V A)
    [Fintype (G.sourceUnionᶜ : Set V)] :
    (0 : ℂ) ∉ spectrum ℂ (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn) := by
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff]
  intro hne
  obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Module.End.eigenspace_zero, LinearMap.mem_ker] at hψ_ker
  have hex : ∃ u₀ : (G.sourceUnionᶜ : Set V), ψ u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hψ_ne (WeightedL2.ext hall)
  obtain ⟨u₀, hu₀⟩ := hex
  have : Nonempty V := ⟨u₀.1⟩
  let ψHat : G.vertexSpace := WeightedL2.subspaceEmbed G.mV G.mV_pos G.sourceUnionᶜ ψ
  have hhat_ker : ψHat ∈ LinearMap.ker G.lapIn := by
    rw [LinearMap.mem_ker]
    have hcomp := congrArg
      (fun f : WeightedL2 (fun u : (G.sourceUnionᶜ : Set V) ↦ G.mV u.1)
          (fun u ↦ G.mV_pos u.1) →ₗ[ℂ] G.vertexSpace ↦ f ψ)
      G.lapIn_subspaceEmbed_compl_sourceUnion
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap] at hcomp
    change G.lapIn ψHat = WeightedL2.subspaceEmbed G.mV G.mV_pos G.sourceUnionᶜ
      (WeightedL2.compress G.mV G.mV_pos G.sourceUnionᶜ G.lapIn ψ) at hcomp
    rw [hcomp, hψ_ker, map_zero]
  obtain ⟨F, hF, f, hf, hmax⟩ := G.exists_max_norm_on_source_of_mem_ker_lapIn hhat_ker
  have hf_not : f ∉ (G.sourceUnionᶜ : Set V) := not_not.mpr (mem_sourceUnion.mpr ⟨F, hF, hf⟩)
  have hf0 : ψHat f = 0 := WeightedL2.subspaceEmbed_apply_not_mem ψ hf_not
  have hψ0 : ψHat u₀.1 = 0 :=
    norm_eq_zero.mp (le_antisymm (by simpa [hf0] using hmax u₀.1) (norm_nonneg _))
  rw [WeightedL2.subspaceEmbed_apply_mem ψ u₀.2] at hψ0
  exact hu₀ hψ0

private lemma rootMultiplicity_prod {ι : Type*} {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → Polynomial R) (x : R) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity x = ∑ i ∈ s, (f i).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfa hprod), ih hfs]

/-- Theorem `theo:zero_io_lap` (in-Laplacian multiplicity): the algebraic multiplicity of `0` as an
eigenvalue of `L⁺` equals the number of source SCCs of `G`. -/
theorem charpoly_rootMultiplicity_zero_lapIn (G : WeightedDigraph V A) :
    G.lapIn.charpoly.rootMultiplicity 0 = {F : Set V | G.IsSourceSCC F}.ncard := by
  classical
  have hF_root : ∀ F : {F : Set V // G.IsSourceSCC F},
      (G.induce F.1).lapIn.charpoly.rootMultiplicity 0 = 1 := fun F ↦ by
    obtain ⟨f₀, hf₀⟩ := F.2.nonempty
    have : Nonempty F.1 := ⟨⟨f₀, hf₀⟩⟩
    obtain ⟨C, hC⟩ := (isSourceSCC_iff.mp F.2).1
    have hsc : (G.induce F.1).IsStronglyConnected := by
      rw [← hC]; exact G.scc_isStronglyConnected_induce C
    exact (Module.End.isSimpleEigenvalue_iff _ 0).mp
      ((G.induce F.1).isSimpleEigenvalue_zero_lapIn_of_isStronglyConnected hsc)
  have hK_root : ∀ (inst : Fintype (G.sourceUnionᶜ : Set V)),
      (@WeightedL2.compress V G.mV G.mV_pos G.sourceUnionᶜ _ inst
        G.lapIn).charpoly.rootMultiplicity 0 = 0 := fun inst ↦
    Polynomial.rootMultiplicity_eq_zero
      ((Module.End.mem_spectrum_iff_isRoot_charpoly _ 0).not.mp
        G.not_zero_mem_spectrum_compress_compl_sourceUnion)
  rw [G.charpoly_lapIn_eq_compress_mul_prod_sources,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun F _ ↦ (LinearMap.charpoly_monic _).ne_zero)),
    hK_root _, zero_add,
    rootMultiplicity_prod Finset.univ _ 0 fun F _ ↦ (LinearMap.charpoly_monic _).ne_zero,
    Finset.sum_congr rfl fun F _ ↦ hF_root F, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← Nat.card_eq_fintype_card]
  exact Nat.card_coe_set_eq {F : Set V | G.IsSourceSCC F}

/-- Theorem `theo:zero_io_lap` (out-Laplacian multiplicity): the algebraic multiplicity of `0` as an
eigenvalue of `L⁻` equals the number of sink SCCs of `G`. -/
theorem charpoly_rootMultiplicity_zero_lapOut (G : WeightedDigraph V A) :
    G.lapOut.charpoly.rootMultiplicity 0 = {S : Set V | G.IsSinkSCC S}.ncard := by
  have hconj : G.reverse.lapIn.charpoly = G.lapOut.charpoly := by
    rw [← G.lapIn_reverse_conj]
    exact (LinearEquiv.charpoly_conj G.reverseVertexEquiv.symm.toLinearEquiv G.reverse.lapIn).symm
  rw [← hconj, G.reverse.charpoly_rootMultiplicity_zero_lapIn]
  congr 1
  ext S
  exact isSourceSCC_reverse_iff

/-- The geometric multiplicity `dim ker(L⁺)` equals the number of source SCCs of `G`. -/
theorem finrank_ker_lapIn (G : WeightedDigraph V A) :
    Module.finrank ℂ (LinearMap.ker G.lapIn) = {F : Set V | G.IsSourceSCC F}.ncard := by
  have hnot := G.not_isDefectiveEigenvalue_zero_lapIn
  rw [Module.End.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly] at hnot
  rw [← Module.End.eigenspace_zero, ← G.charpoly_rootMultiplicity_zero_lapIn]
  exact le_antisymm (Module.End.finrank_eigenspace_le_rootMultiplicity_charpoly G.lapIn 0)
    (le_of_not_gt hnot)

/-- The geometric multiplicity `dim ker(L⁻)` equals the number of sink SCCs of `G`. -/
theorem finrank_ker_lapOut (G : WeightedDigraph V A) :
    Module.finrank ℂ (LinearMap.ker G.lapOut) = {S : Set V | G.IsSinkSCC S}.ncard := by
  have hnot := G.not_isDefectiveEigenvalue_zero_lapOut
  rw [Module.End.isDefectiveEigenvalue_iff_finrank_eigenspace_lt_rootMultiplicity_charpoly] at hnot
  rw [← Module.End.eigenspace_zero, ← G.charpoly_rootMultiplicity_zero_lapOut]
  exact le_antisymm (Module.End.finrank_eigenspace_le_rootMultiplicity_charpoly G.lapOut 0)
    (le_of_not_gt hnot)

/-- Theorem `theo:zero_io_lap` (in-Laplacian simplicity): `0` is a simple eigenvalue of `L⁺` iff
`G` has a unique source SCC. -/
theorem isSimpleEigenvalue_zero_lapIn_iff (G : WeightedDigraph V A) :
    Module.End.IsSimpleEigenvalue G.lapIn 0 ↔ ∃! F : Set V, G.IsSourceSCC F := by
  rw [Module.End.isSimpleEigenvalue_iff, G.charpoly_rootMultiplicity_zero_lapIn, Set.ncard_eq_one]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, ?_, fun F' hF' ↦ ?_⟩
    · have : F ∈ {F : Set V | G.IsSourceSCC F} := by rw [hF]; exact Set.mem_singleton F
      exact this
    · have : F' ∈ {F : Set V | G.IsSourceSCC F} := hF'
      rw [hF, Set.mem_singleton_iff] at this
      exact this
  · rintro ⟨F, hF, huniq⟩
    refine ⟨F, Set.ext fun F' ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ huniq F' h, fun h ↦ h ▸ hF⟩

/-- Theorem `theo:zero_io_lap` (out-Laplacian simplicity): `0` is a simple eigenvalue of `L⁻` iff
`G` has a unique sink SCC. -/
theorem isSimpleEigenvalue_zero_lapOut_iff (G : WeightedDigraph V A) :
    Module.End.IsSimpleEigenvalue G.lapOut 0 ↔ ∃! S : Set V, G.IsSinkSCC S := by
  rw [Module.End.isSimpleEigenvalue_iff, G.charpoly_rootMultiplicity_zero_lapOut, Set.ncard_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_, fun S' hS' ↦ ?_⟩
    · have : S ∈ {S : Set V | G.IsSinkSCC S} := by rw [hS]; exact Set.mem_singleton S
      exact this
    · have : S' ∈ {S : Set V | G.IsSinkSCC S} := hS'
      rw [hS, Set.mem_singleton_iff] at this
      exact this
  · rintro ⟨S, hS, huniq⟩
    refine ⟨S, Set.ext fun S' ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ huniq S' h, fun h ↦ h ▸ hS⟩

end ZeroSpectrumAndMultiplicity

section DirectedComponents

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Corollary `cor:one_dir_comp`: `G` has a unique directed component iff `0` is a simple
eigenvalue of both `L⁺` and `L⁻`. -/
theorem unique_dirComponentVerts_iff_isSimpleEigenvalue_zero (G : WeightedDigraph V A) :
    (∃! U : Set V, ∃ F S : Set V,
        G.AreConnectedSourceSink F S ∧ U = G.dirComponentVerts F S) ↔
      Module.End.IsSimpleEigenvalue G.lapIn 0 ∧ Module.End.IsSimpleEigenvalue G.lapOut 0 := by
  rw [G.isSimpleEigenvalue_zero_lapIn_iff, G.isSimpleEigenvalue_zero_lapOut_iff]
  constructor
  · intro h
    have ⟨U, ⟨F, S, hFS, _⟩, _⟩ := h
    obtain ⟨f, _⟩ := (areConnectedSourceSink_iff.mp hFS).1.nonempty
    have : Nonempty V := ⟨f⟩
    exact (G.unique_dirComponentVerts_iff).mp h
  · intro h
    have ⟨F, hF, _⟩ := h.1
    obtain ⟨f, _⟩ := hF.nonempty
    have : Nonempty V := ⟨f⟩
    exact (G.unique_dirComponentVerts_iff).mpr h

/-- Every finite nonempty `d`-connected weighted digraph has `0` as a simple eigenvalue of both
`L⁺` and `L⁻`. -/
theorem IsDConnected.isSimpleEigenvalue_zero_lapIn_and_lapOut [Nonempty V]
    {G : WeightedDigraph V A} (h : G.IsDConnected) :
    Module.End.IsSimpleEigenvalue G.lapIn 0 ∧ Module.End.IsSimpleEigenvalue G.lapOut 0 :=
  ⟨(G.isSimpleEigenvalue_zero_lapIn_iff).mpr h.unique_source_and_sink.1,
   (G.isSimpleEigenvalue_zero_lapOut_iff).mpr h.unique_source_and_sink.2⟩

end DirectedComponents

end WeightedDigraph

end Papers.arxiv_2305_16773
