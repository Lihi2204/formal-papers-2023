module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2304_00345.HypergraphLaplacian
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete Topological Hypergraph Examples

This module formalizes the worked three-vertex (`Fin 3`, shifting `1, 2, 3` to `0, 1, 2`) and
six-vertex (`Fin 6`) topological hypergraph examples, proving their infimum chain spaces,
orthonormal bases, boundary matrices, Laplacian matrices, Betti numbers, and exact spectra under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345
open scoped Hypergraph InnerProductSpace Matrix

local notation "AmbCplx" => ambientHypergraphHilbertComplex
local notation "HypCplx" => hypergraphHilbertComplex
local notation "cellOf" => ambientHyperedgeOfFinset
local notation "eSingle" => EuclideanSpace.single
local notation "InfSub" => hypergraphRealInfSubmodule
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "hypLap" => hypergraphLaplacian
local notation "isSymLap" => isSymmetric_hypergraphLaplacian

/-! ### 1. Shared helpers for finite hypergraph examples and spectral verification -/

section Helpers
private theorem cell_ext {V : Type*} {p : ℕ} {c d : AmbientHyperedge V p} (h : c.1.1 = d.1.1) :
    c = d := AbstractSimplicialComplex.RealizationCell.ext h
private def hypergraphOfFinsets {V : Type*} (edges : Finset (Finset V)) : _root_.Hypergraph V :=
  ⟨Set.univ, (fun s : Finset V ↦ (s : Set V)) '' (edges : Set (Finset V)),
    fun _ _ ↦ Set.subset_univ _⟩
private theorem mem_hypergraphOfFinsets_edgeSet {V : Type*} (edges : Finset (Finset V))
    (s : Finset V) : (s : Set V) ∈ E(hypergraphOfFinsets edges) ↔ s ∈ edges :=
  ⟨fun ⟨_, ht, hts⟩ ↦ (Finset.coe_injective hts) ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩
private theorem mem_chainSubmodule_euclid_iff {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (Finset V)) (p : ℕ) (x : (AmbCplx V).chain p) :
    (AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V p)).symm x ∈
        hypergraphChainSubmodule (hypergraphOfFinsets edges) ℝ p ↔
      ∀ c : AmbientHyperedge V p, c.1.1 ∉ edges → x c = 0 := by
  rw [mem_hypergraphChainSubmodule_iff]; simp only [Finsupp.mem_support_iff, ne_eq,
    AlgebraicTopology.finsuppEquivEuclideanSpace_symm_apply, mem_hypergraphOfFinsets_edgeSet]
  exact ⟨fun h c hc ↦ by_contra fun hxc ↦ hc (h c hxc),
    fun h c hxc ↦ by_contra fun hc ↦ hxc (h c hc)⟩
private theorem mem_infSub_zero_iff {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (Finset V)) (x : (AmbCplx V).chain 0) :
    x ∈ InfSub (hypergraphOfFinsets edges) 0 ↔ ∀ c, c.1.1 ∉ edges → x c = 0 := by
  rw [mem_hypergraphRealInfSubmodule_iff, mem_hypergraphInfSubmodule_zero,
    mem_chainSubmodule_euclid_iff]
private theorem mem_infSub_succ_iff {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (Finset V)) (p : ℕ) (x : (AmbCplx V).chain (p + 1)) :
    x ∈ InfSub (hypergraphOfFinsets edges) (p + 1) ↔ (∀ c, c.1.1 ∉ edges → x c = 0) ∧
      (∀ d, d.1.1 ∉ edges → ((AmbCplx V).d p x) d = 0) := by
  rw [mem_hypergraphRealInfSubmodule_iff, mem_hypergraphInfSubmodule_succ,
    mem_chainSubmodule_euclid_iff, ← ambientHypergraphHilbertComplex_d_symm,
    mem_chainSubmodule_euclid_iff]
private theorem infSub_eq_bot_of_card_le {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (Finset V)) {p : ℕ} (hcard : ∀ s ∈ edges, s.card ≤ p + 1) :
    InfSub (hypergraphOfFinsets edges) (p + 1) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext c
  refine ((mem_infSub_succ_iff edges p x).mp hx).1 c fun hmem ↦ ?_
  have := hcard c.1.1 hmem; have := c.2; omega
private def basisGeThreeOfCardLe {V : Type*} [Fintype V] [LinearOrder V]
    (edges : Finset (Finset V)) (hcard : ∀ s ∈ edges, s.card ≤ 3) (n : ℕ) :
    OrthonormalBasis (Fin 0) ℝ ((HypCplx (hypergraphOfFinsets edges)).chain (n + 3)) :=
  have hbot := infSub_eq_bot_of_card_le edges (p := n + 2) fun s hs ↦
    (hcard s hs).trans (by omega)
  OrthonormalBasis.mk (v := Fin.elim0) (orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i) (fun x _ ↦ by
    rw [show x = 0 from Subtype.ext <| (Submodule.mem_bot ℝ).mp (hbot ▸ x.2)]
    exact (Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _))).zero_mem)
private theorem cell_ne_of_ne {V : Type*} {p : ℕ} {s t : Finset V}
    {hs : s.card = p + 1} {ht : t.card = p + 1} (hne : s ≠ t) : cellOf s hs ≠ cellOf t ht :=
  fun h ↦ hne (congrArg (fun c : AmbientHyperedge V p ↦ c.1.1) h)
private theorem inner_single_cell {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {s t : Finset V} (hs : s.card = p + 1) (ht : t.card = p + 1) :
    ⟪eSingle (cellOf s hs) (1 : ℝ), eSingle (cellOf t ht) (1 : ℝ)⟫_ℝ =
      if s = t then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
    PiLp.single_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h, cell_ne_of_ne h]
private theorem sum_single_eq_of_eq_zero_outside {α : Type*} [DecidableEq α]
    (x : EuclideanSpace ℝ α) {m : ℕ} (cells : Fin m → α) (hinj : ∀ i j, cells i = cells j → i = j)
    (hx : ∀ a ∉ Set.range cells, x a = 0) :
    x = ∑ i : Fin m, x (cells i) • eSingle (cells i) 1 := by
  ext a; change x.ofLp a = (∑ i, x (cells i) • eSingle (cells i) (1 : ℝ)).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases ha : a ∈ Set.range cells
  · obtain ⟨i, rfl⟩ := ha; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [show cells i ≠ cells j from fun h ↦ hji (hinj j i h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hx a ha]; symm
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show a ≠ cells j from fun h ↦ ha ⟨j, h.symm⟩]
private def stdSubmoduleVec {V : Type*} [Fintype V] [LinearOrder V] (H : _root_.Hypergraph V)
    (p : ℕ) {m : ℕ} (cells : Fin m → AmbientHyperedge V p)
    (hiff : ∀ x : (AmbCplx V).chain p, x ∈ InfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0)
    (i : Fin m) : (HypCplx H).chain p :=
  ⟨eSingle (cells i) (1 : ℝ), (hiff _).mpr fun a ha ↦ by
    rw [PiLp.single_apply]; simp [show a ≠ cells i from fun heq ↦ ha ⟨i, heq.symm⟩]⟩
private def stdSubmoduleOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V]
    (H : _root_.Hypergraph V) (p : ℕ) {m : ℕ} (cells : Fin m → AmbientHyperedge V p)
    (hinj : ∀ i j, cells i = cells j → i = j)
    (hiff : ∀ x : (AmbCplx V).chain p, x ∈ InfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0) :
    OrthonormalBasis (Fin m) ℝ ((HypCplx H).chain p) :=
  OrthonormalBasis.mk (v := stdSubmoduleVec H p cells hiff)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪(stdSubmoduleVec H p cells hiff i).1,
        (stdSubmoduleVec H p cells hiff j).1⟫_ℝ = if i = j then 1 else 0
      dsimp only [stdSubmoduleVec]; rw [EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_trivial, one_mul, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show cells i ≠ cells j from fun h ↦ hij (hinj i j h)])
    (fun x _ ↦ by
      have hx : x = ∑ i : Fin m, x.1 (cells i) • stdSubmoduleVec H p cells hiff i :=
        Subtype.ext <| (sum_single_eq_of_eq_zero_outside x.1 cells hinj ((hiff x.1).mp x.2)).trans
          (map_sum (InfSub H p).subtype (fun i : Fin m ↦ x.1 (cells i) •
            (stdSubmoduleVec H p cells hiff i : InfSub H p)) Finset.univ).symm
      rw [hx]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
private theorem coe_stdSubmoduleOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V]
    {H : _root_.Hypergraph V} {p m : ℕ} {cells : Fin m → AmbientHyperedge V p}
    {hinj : ∀ i j, cells i = cells j → i = j}
    {hiff : ∀ x : (AmbCplx V).chain p, x ∈ InfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0}
    (i : Fin m) : ((stdSubmoduleOrthonormalBasis H p cells hinj hiff i).1 : (AmbCplx V).chain p) =
      eSingle (cells i) (1 : ℝ) := by
  have h : stdSubmoduleOrthonormalBasis H p cells hinj hiff i =
      stdSubmoduleVec H p cells hiff i :=
    congrFun (OrthonormalBasis.coe_mk (v := stdSubmoduleVec H p cells hiff) _ _) i
  rw [h]; rfl
private theorem ambient_d_single {V : Type*} [Fintype V] [LinearOrder V] (n : ℕ)
    (c : AmbientHyperedge V (n + 1)) : (AmbCplx V).d n (eSingle c 1) =
      ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) • eSingle (c.face j) 1 := by
  have hsingle : ∀ {m : ℕ} (d : AmbientHyperedge V m), eSingle d (1 : ℝ) =
      AlgebraicTopology.finsuppEquivEuclideanSpace (AmbientHyperedge V m) (Finsupp.single d 1) :=
    fun d ↦ by ext i; rw [AlgebraicTopology.finsuppEquivEuclideanSpace_apply, PiLp.single_apply,
      Finsupp.single_apply]; by_cases hid : i = d <;> simp [hid, Ne.symm]
  rw [hsingle c, ambientHypergraphHilbertComplex_d_finsupp,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ← hsingle (c.face j)]
private theorem ambient_d_apply_coord {V : Type*} [Fintype V] [LinearOrder V] (n : ℕ)
    (x : (AmbCplx V).chain (n + 1)) (d : AmbientHyperedge V n) : ((AmbCplx V).d n x) d =
      ∑ c : AmbientHyperedge V (n + 1), x c * ((AmbCplx V).d n (eSingle c 1)) d := by
  have hx : x = ∑ c : AmbientHyperedge V (n + 1), x c • eSingle c (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (AmbientHyperedge V (n + 1)) ℝ).sum_repr x).symm
  have hdx : (AmbCplx V).d n x = ∑ c, x c • (AmbCplx V).d n (eSingle c (1 : ℝ)) := by
    conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun c _ ↦ map_smul _ _ _
  rw [hdx]; change (∑ c, x c • ((AmbCplx V).d n (eSingle c (1 : ℝ)))).ofLp d = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.smul_apply, smul_eq_mul]
private theorem ambient_d_single_apply_eq_zero_of_not_subset {V : Type*} [Fintype V]
    [LinearOrder V] {n : ℕ} (c : AmbientHyperedge V (n + 1)) (d : AmbientHyperedge V n)
    (h : ¬ d.1.1 ⊆ c.1.1) : ((AmbCplx V).d n (eSingle c (1 : ℝ))) d = 0 := by
  rw [ambient_d_single]; change (∑ j : Fin (n + 2),
    (-1 : ℝ) ^ (j : ℕ) • eSingle (c.face j) (1 : ℝ)).ofLp d = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    simp [PiLp.smul_apply, smul_eq_mul,
      show c.face j ≠ d from fun heq ↦ h (heq ▸ c.face_val_subset j)]
private theorem coord_eq_zero_of_unique_coboundary {V : Type*} [Fintype V] [LinearOrder V]
    {edges : Finset (Finset V)} {p : ℕ} {x : (AmbCplx V).chain (p + 1)}
    (hx : x ∈ InfSub (hypergraphOfFinsets edges) (p + 1))
    (c₀ : AmbientHyperedge V (p + 1)) (d₀ : AmbientHyperedge V p) (hd₀ : d₀.1.1 ∉ edges)
    (huniq : ∀ c : AmbientHyperedge V (p + 1), c.1.1 ∈ edges → d₀.1.1 ⊆ c.1.1 → c = c₀)
    (hnz : ((AmbCplx V).d p (eSingle c₀ (1 : ℝ))) d₀ ≠ 0) : x c₀ = 0 := by
  obtain ⟨hx_sup, hdx⟩ := (mem_infSub_succ_iff edges p x).mp hx
  have hzero := hdx d₀ hd₀; rw [ambient_d_apply_coord p x d₀, Finset.sum_eq_single c₀] at hzero
  · exact (mul_eq_zero.mp hzero).resolve_right hnz
  · intro c _ hcc₀; by_cases hcE : c.1.1 ∈ edges
    · rw [ambient_d_single_apply_eq_zero_of_not_subset c d₀ fun hs ↦ hcc₀ (huniq c hcE hs),
        mul_zero]
    · rw [hx_sup c hcE, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ c₀) hmem
private theorem mem_infSubmodule_of_powersetCard {V : Type*} [Fintype V] [LinearOrder V]
    {edges : Finset (Finset V)} {p m : ℕ} (cells : Fin m → AmbientHyperedge V (p + 1))
    (hinj : ∀ i j, cells i = cells j → i = j) (hE : ∀ i, (cells i).1.1 ∈ edges)
    (hfaces : ∀ i, ∀ t ∈ (cells i).1.1.powersetCard (p + 1), t ∈ edges)
    {x : (AmbCplx V).chain (p + 1)} (hx : ∀ c ∉ Set.range cells, x c = 0) :
    x ∈ InfSub (hypergraphOfFinsets edges) (p + 1) := by
  rw [mem_infSub_succ_iff]; refine ⟨fun c hc ↦ hx c fun ⟨i, hi⟩ ↦ hc (hi ▸ hE i), fun d hd ↦ ?_⟩
  rw [sum_single_eq_of_eq_zero_outside x cells hinj hx, map_sum]
  change (∑ i : Fin m, (AmbCplx V).d p (x (cells i) • eSingle (cells i) (1 : ℝ))).ofLp d = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul,
      ambient_d_single_apply_eq_zero_of_not_subset (cells i) d
        fun hsub ↦ hd (hfaces i d.1.1 (Finset.mem_powersetCard.mpr ⟨hsub, d.2⟩)), mul_zero]
private theorem cell_vertexEmbedding_eq {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AmbientHyperedge V n) (g : Fin (n + 1) → V) (hg : StrictMono g)
    (himg : Finset.univ.image g = c.1.1) : ∀ i, c.vertexEmbedding i = g i := by
  have hc := congrArg (fun s : Finset V ↦ (s : Set V)) c.image_vertexEmbedding
  have hg' := congrArg (fun s : Finset V ↦ (s : Set V)) himg
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc hg'
  exact congrFun
    ((c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hg).mp (hc.trans hg'.symm))
private theorem face_eq_of_erase {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AmbientHyperedge V (n + 1)) (j : Fin (n + 2)) {s : Finset V} (hs : s.card = n + 1)
    (h : c.1.1.erase (c.vertexEmbedding j) = s) : c.face j = cellOf s hs :=
  cell_ext (c.face_val j ▸ h)
private theorem inner_ambient_d_zero_pair_singleton {V : Type*} [Fintype V] [LinearOrder V]
    {a b v : V} (hab : a < b) {hab_c : ({a, b} : Finset V).card = 2}
    {hv_c : ({v} : Finset V).card = 1} :
    ⟪(AmbCplx V).d 0 (eSingle (cellOf {a, b} hab_c) 1), eSingle (cellOf {v} hv_c) 1⟫_ℝ =
      (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  let c := cellOf ({a, b} : Finset V) hab_c
  have hv := cell_vertexEmbedding_eq c ![a, b]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab)
    (by ext x; simp [c, Fin.exists_fin_two, eq_comm])
  have hf0 := face_eq_of_erase c 0 (Finset.card_singleton b)
    (by rw [hv 0]; simp [c, Finset.erase_insert (mt Finset.mem_singleton.mp hab.ne)])
  have hf1 := face_eq_of_erase c 1 (Finset.card_singleton a) (by
    rw [hv 1]; simp [c, Finset.pair_comm,
      Finset.erase_insert (mt Finset.mem_singleton.mp hab.ne.symm)])
  have hd : (AmbCplx V).d 0 (eSingle c 1) = eSingle (cellOf {b} (Finset.card_singleton b)) 1 -
      eSingle (cellOf {a} (Finset.card_singleton a)) 1 := by
    rw [ambient_d_single 0 c, Fin.sum_univ_two, hf0, hf1]; norm_num; rw [sub_eq_add_neg]
  rw [show cellOf {a, b} hab_c = c from rfl, hd, inner_sub_left, inner_single_cell,
    inner_single_cell]; simp only [Finset.singleton_inj]
private theorem ambient_d_zero_pair_apply {V : Type*} [Fintype V] [LinearOrder V] {a b v : V}
    (hab : a < b) {hab_c : ({a, b} : Finset V).card = 2} {hv_c : ({v} : Finset V).card = 1} :
    ((AmbCplx V).d 0 (eSingle (cellOf {a, b} hab_c) 1)) (cellOf {v} hv_c) =
      (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  have h := inner_ambient_d_zero_pair_singleton hab (hab_c := hab_c) (hv_c := hv_c)
  rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
private theorem inner_ambient_d_one_triple_pair {V : Type*} [Fintype V] [LinearOrder V]
    {a b d u v : V} (hab : a < b) (hbd : b < d)
    {habd_c : ({a, b, d} : Finset V).card = 3} {huv_c : ({u, v} : Finset V).card = 2} :
    ⟪(AmbCplx V).d 1 (eSingle (cellOf {a, b, d} habd_c) 1), eSingle (cellOf {u, v} huv_c) 1⟫_ℝ =
      (if ({b, d} : Finset V) = {u, v} then 1 else 0) -
        (if ({a, d} : Finset V) = {u, v} then 1 else 0) +
        (if ({a, b} : Finset V) = {u, v} then 1 else 0) := by
  have had := hab.trans hbd; let c := cellOf ({a, b, d} : Finset V) habd_c
  have hv := cell_vertexEmbedding_eq c ![a, b, d]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption)
    (by ext x; simp [c, Fin.exists_fin_succ, eq_comm])
  have hf0 := face_eq_of_erase c 0 (Finset.card_pair hbd.ne) (by
    rw [hv 0]; ext x; by_cases hxa : x = a <;> simp [c, hxa, hab.ne, had.ne])
  have hf1 := face_eq_of_erase c 1 (Finset.card_pair had.ne) (by
    rw [hv 1]; ext x; by_cases hxb : x = b <;> simp [c, hxb, hab.ne.symm, hbd.ne])
  have hf2 := face_eq_of_erase c 2 (Finset.card_pair hab.ne) (by
    rw [hv 2]; ext x; by_cases hxd : x = d <;> simp [c, hxd, had.ne.symm, hbd.ne.symm])
  have hd : (AmbCplx V).d 1 (eSingle c 1) = eSingle (cellOf {b, d} (Finset.card_pair hbd.ne)) 1 -
      eSingle (cellOf {a, d} (Finset.card_pair had.ne)) 1 +
      eSingle (cellOf {a, b} (Finset.card_pair hab.ne)) 1 := by
    rw [ambient_d_single 1 c, Fin.sum_univ_three, hf0, hf1, hf2]; norm_num; abel
  rw [show cellOf {a, b, d} habd_c = c from rfl, hd, inner_add_left, inner_sub_left,
    inner_single_cell _ huv_c, inner_single_cell _ huv_c, inner_single_cell _ huv_c]
private theorem ambient_d_one_triple_apply {V : Type*} [Fintype V] [LinearOrder V]
    {a b d u v : V} (hab : a < b) (hbd : b < d)
    {habd_c : ({a, b, d} : Finset V).card = 3} {huv_c : ({u, v} : Finset V).card = 2} :
    ((AmbCplx V).d 1 (eSingle (cellOf {a, b, d} habd_c) 1)) (cellOf {u, v} huv_c) =
      (if ({b, d} : Finset V) = {u, v} then 1 else 0) -
        (if ({a, d} : Finset V) = {u, v} then 1 else 0) +
        (if ({a, b} : Finset V) = {u, v} then 1 else 0) := by
  have h := inner_ambient_d_one_triple_pair hab hbd (habd_c := habd_c) (huv_c := huv_c)
  rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
private theorem antitone_fin_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : Antitone f := by
  have hnat : ∀ b a : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a ≤ b → f ⟨b, hb⟩ ≤ f ⟨a, ha⟩ := by
    intro b; induction b with
    | zero => intro a ha _ hab; obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ k ih =>
      intro a ha _ hab; rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (h ⟨k, by omega⟩).trans (ih a ha (by omega) (Nat.lt_succ_iff.mp hlt))
  exact fun a b hab ↦ hnat b.1 a.1 a.2 b.2 hab
private theorem vec_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hk : v k ≠ 0) :
    v ≠ 0 := fun h ↦ hk (congrFun h k)
private theorem spectral_betti_of_orthogonal_eigs {V : Type*} [Fintype V] [LinearOrder V]
    (H : _root_.Hypergraph V) (p n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ((HypCplx H).chain p))
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (hypLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) (v : Fin n → Fin n → ℝ) (hv_nz : ∀ i, v i ≠ 0)
    (hv_orth : ∀ i j, i < j → dotProduct (v i) (v j) = 0) {μd μa : Fin n → ℝ} (hμ : Antitone μd)
    (hrev : ∀ i, μa i = μd i.rev) (heig : ∀ i, M *ᵥ v i = μd i • v i)
    (c : ℕ) (hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ μa i = 0) = c) :
    (∀ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i)) ∧
      (∀ k : Fin (Module.finrank ℝ ((HypCplx H).chain p)), ascEig (hypLap H p) (isSymLap H p) k =
          μa (Fin.cast ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)) k)) ∧
      (hypergraphBetti H ℝ p = c ∧ (HypCplx H).bettiNumber p = c) := by
  let T := hypLap H p; have hT := isSymLap H p
  let x : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (v i)
  have hx_nz : ∀ i, x i ≠ 0 := fun i h ↦ hv_nz i (congrArg WithLp.ofLp h)
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (‖x i‖⁻¹) • x i
  have hu_orth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [u, hij.ne, ite_false, real_inner_smul_left, real_inner_smul_right, mul_eq_zero]
      exact Or.inr (Or.inr <| by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; exact hv_orth i j hij)
    · simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx_nz i))]
    · simp only [u, hij.ne', ite_false, real_inner_smul_left, real_inner_smul_right, mul_eq_zero]
      exact Or.inr (Or.inr <| by rw [EuclideanSpace.inner_toLp_toLp]; exact hv_orth j i hij)
  let w₀ : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hu_orth (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have hw₀_eig : ∀ i, M.toEuclideanLin (w₀ i) = μd i • w₀ i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]; apply WithLp.ofLp_injective
    change M *ᵥ ((‖x i‖⁻¹) • v i) = μd i • ((‖x i‖⁻¹) • v i)
    rw [Matrix.mulVec_smul, heig i, smul_comm]
  have hSymM : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have heigM := hSymM.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w₀ hμ hw₀_eig
  have hM₀ : ∀ i : Fin (Fintype.card (Fin n)),
      hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i) := fun i ↦ by
    change hSymM.eigenvalues finrank_euclideanSpace i = _
    rw [hSymM.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin
      (Fintype.card_fin n) i, heigM]
  let w := w₀.map b.repr.symm
  have hInter : ∀ y, T (b.repr.symm y) = b.repr.symm (M.toEuclideanLin y) := fun y ↦ by
    apply b.repr.injective; rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective; ext i
    have hEntry : ∀ j, b.repr (T (b j)) i = M i j := fun j ↦ by
      rw [← hMat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]; rfl
    change (b.repr (T (b.repr.symm y))).ofLp i = (M *ᵥ y.ofLp) i
    rw [← b.sum_repr_symm y, map_sum, map_sum]; simp_rw [map_smul]
    change (∑ j : Fin n, y.ofLp j • b.repr (T (b j))).ofLp i = ∑ j : Fin n, M i j * y.ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      change y.ofLp j * (b.repr (T (b j))).ofLp i = M i j * y.ofLp j; rw [hEntry j, mul_comm]
  have hdim : Module.finrank ℝ ((HypCplx H).chain p) = n :=
    (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)
  have heigT := hT.eigenvalues_eq_of_eigenbasis hdim w hμ fun i ↦ by
    change T (b.repr.symm (w₀ i)) = μd i • b.repr.symm (w₀ i); rw [hInter, hw₀_eig, map_smul]
  have hasc : ∀ k : Fin (Module.finrank ℝ ((HypCplx H).chain p)),
      ascEig T hT k = μa (Fin.cast hdim k) := fun k ↦ by
    rw [AlgebraicTopology.ascEigenvalue_def, hT.eigenvalues_cast rfl hdim hdim k.rev, heigT, hrev]
    congr 1; ext; simp [Fin.rev, hdim]
  have hzero : AlgebraicTopology.zeroEigenvalueCount T hT = c := by
    rw [AlgebraicTopology.zeroEigenvalueCount_def, ← hcard]
    refine Finset.card_equiv (Fin.revPerm.trans (finCongr hdim)) fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_apply]
    have h1 := hasc i.rev; rw [AlgebraicTopology.ascEigenvalue_def, Fin.rev_rev] at h1; rw [h1]
  refine ⟨hM₀, hasc, ?_⟩
  rw [bettiNumber_hypergraphHilbertComplex_eq, ← zeroEigenvalueCount_hypergraphLaplacian_eq_betti,
    hzero]; exact ⟨rfl, rfl⟩
end Helpers

/-! ### 2. First worked hypergraph example (`Fin 3`, 0-indexed `0, 1, 2`) -/

section Example1
/-- Edge family of the 3-vertex hypergraph example on `Fin 3` (`0, 1, 2` shifting `1, 2, 3`). -/
@[expose] def ex1Edges : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
/-- The three-vertex hypergraph on `Fin 3` (`0, 1, 2` shifting `1, 2, 3`). -/
def hypergraphEx1 : _root_.Hypergraph (Fin 3) := hypergraphOfFinsets ex1Edges
/-- Vertex set of `hypergraphEx1` is `Set.univ`. -/
theorem hypergraphEx1_vertexSet : V(hypergraphEx1) = Set.univ := by rfl
/-- Edge membership characterization of `hypergraphEx1`. -/
@[simp] theorem mem_hypergraphEx1_edgeSet (s : Finset (Fin 3)) :
    (s : Set (Fin 3)) ∈ E(hypergraphEx1) ↔ s ∈ ex1Edges := mem_hypergraphOfFinsets_edgeSet _ s
private theorem fin3_zero_eq (c : AmbientHyperedge (Fin 3) 0) :
    c = cellOf {0} (by decide) ∨ c = cellOf {1} (by decide) ∨ c = cellOf {2} (by decide) := by
  rcases (by decide : ∀ s : Finset (Fin 3), s.card = 1 → s = {0} ∨ s = {1} ∨ s = {2})
      c.1.1 c.2 with h | h | h
  exacts [Or.inl (cell_ext h), Or.inr (Or.inl (cell_ext h)), Or.inr (Or.inr (cell_ext h))]
private theorem fin3_one_eq (c : AmbientHyperedge (Fin 3) 1) : c = cellOf {0, 1} (by decide) ∨
    c = cellOf {0, 2} (by decide) ∨ c = cellOf {1, 2} (by decide) := by
  rcases (by decide : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2})
      c.1.1 c.2 with h | h | h
  exacts [Or.inl (cell_ext h), Or.inr (Or.inl (cell_ext h)), Or.inr (Or.inr (cell_ext h))]
private theorem fin3_two_eq (c : AmbientHyperedge (Fin 3) 2) : c = cellOf {0, 1, 2} (by decide) :=
  cell_ext ((by decide : ∀ s : Finset (Fin 3), s.card = 3 → s = {0, 1, 2}) c.1.1 c.2)

/-- Characterization of degree-`0` infimum chains of `hypergraphEx1`: `{2}` vanishes. -/
theorem hypergraphEx1_chain_zero_iff (x : (AmbCplx (Fin 3)).chain 0) :
    x ∈ InfSub hypergraphEx1 0 ↔ x (cellOf {2} (by decide)) = 0 := by
  change x ∈ InfSub (hypergraphOfFinsets ex1Edges) 0 ↔ _; rw [mem_infSub_zero_iff]
  refine ⟨fun h ↦ h _ (by decide), fun hx c hc ↦ ?_⟩
  rcases fin3_zero_eq c with rfl | rfl | rfl
  exacts [absurd (by decide) hc, absurd (by decide) hc, hx]
/-- Degree-`1` infimum chains of `hypergraphEx1`: `{0, 2}` and `{1, 2}` sum to `0`. -/
theorem hypergraphEx1_chain_one_iff (x : (AmbCplx (Fin 3)).chain 1) : x ∈ InfSub hypergraphEx1 1 ↔
    x (cellOf {0, 2} (by decide)) + x (cellOf {1, 2} (by decide)) = 0 := by
  change x ∈ InfSub (hypergraphOfFinsets ex1Edges) 1 ↔ _; rw [mem_infSub_succ_iff]
  let c01 : AmbientHyperedge (Fin 3) 1 := cellOf {0, 1} (by decide)
  let c02 : AmbientHyperedge (Fin 3) 1 := cellOf {0, 2} (by decide)
  let c12 : AmbientHyperedge (Fin 3) 1 := cellOf {1, 2} (by decide)
  let v2 : AmbientHyperedge (Fin 3) 0 := cellOf {2} (by decide)
  have hd01 := ambient_d_single_apply_eq_zero_of_not_subset c01 v2 (by decide)
  have hd02 : ((AmbCplx (Fin 3)).d 0 (eSingle c02 1)) v2 = 1 := by
    simpa [c02, v2] using ambient_d_zero_pair_apply (V := Fin 3) (by decide : (0 : Fin 3) < 2)
      (hab_c := c02.2) (hv_c := v2.2)
  have hd12 : ((AmbCplx (Fin 3)).d 0 (eSingle c12 1)) v2 = 1 := by
    simpa [c12, v2] using ambient_d_zero_pair_apply (V := Fin 3) (by decide : (1 : Fin 3) < 2)
      (hab_c := c12.2) (hv_c := v2.2)
  have hsum : ((AmbCplx (Fin 3)).d 0 x) v2 = x c02 + x c12 := by
    rw [ambient_d_apply_coord 0 x v2]
    have huniv : (Finset.univ : Finset (AmbientHyperedge (Fin 3) 1)) = {c01, c02, c12} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin3_one_eq c
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hd01, hd02, hd12]
    · ring
    · exact Finset.mem_singleton.not.mpr (cell_ne_of_ne (by decide))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cell_ne_of_ne (by decide), cell_ne_of_ne (by decide)⟩
  refine ⟨fun ⟨_, hdx⟩ ↦ hsum ▸ hdx v2 (by decide), fun hzero ↦ ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩⟩
  · rcases fin3_one_eq c with rfl | rfl | rfl <;> exact absurd (by decide) hc
  · rcases fin3_zero_eq d with rfl | rfl | rfl
    exacts [absurd (by decide) hd, absurd (by decide) hd, by rw [hsum, hzero]]
/-- Every ambient `2`-chain lies in `Inf_2(hypergraphEx1; ℝ)`. -/
theorem hypergraphEx1_chain_two_iff (x : (AmbCplx (Fin 3)).chain 2) :
    x ∈ InfSub hypergraphEx1 2 := by
  change x ∈ InfSub (hypergraphOfFinsets ex1Edges) 2; rw [mem_infSub_succ_iff]
  refine ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · rw [fin3_two_eq c] at hc; exact absurd (by decide) hc
  · rcases fin3_one_eq d with rfl | rfl | rfl <;> exact absurd (by decide) hd
/-- In degrees `p ≥ 3`, the infimum submodule of `hypergraphEx1` is `⊥`. -/
theorem hypergraphEx1_chain_ge_three_eq_bot (n : ℕ) : InfSub hypergraphEx1 (n + 3) = ⊥ :=
  infSub_eq_bot_of_card_le ex1Edges fun s hs ↦
    ((by decide : ∀ t ∈ ex1Edges, t.card ≤ 3) s hs).trans (by omega)

/-- Standard orthonormal basis `{ {0}, {1} }` of `Inf_0(hypergraphEx1; ℝ)`. -/
def ex1Basis0 : OrthonormalBasis (Fin 2) ℝ ((HypCplx hypergraphEx1).chain 0) :=
  stdSubmoduleOrthonormalBasis hypergraphEx1 0 ![cellOf {0} (by decide), cellOf {1} (by decide)]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (cell_ne_of_ne (by decide)))
    (fun x ↦ (hypergraphEx1_chain_zero_iff x).trans ⟨fun h c hc ↦ by
      rcases fin3_zero_eq c with rfl | rfl | rfl
      exacts [absurd ⟨0, rfl⟩ hc, absurd ⟨1, rfl⟩ hc, h],
      fun h ↦ h _ fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact cell_ne_of_ne (by decide) hi⟩)
@[simp] theorem coe_ex1Basis0_apply (i : Fin 2) : ((ex1Basis0 i).1 : (AmbCplx (Fin 3)).chain 0) =
    match i with
    | 0 => eSingle (cellOf ({0} : Finset (Fin 3)) (Finset.card_singleton _)) (1 : ℝ)
    | 1 => eSingle (cellOf ({1} : Finset (Fin 3)) (Finset.card_singleton _)) (1 : ℝ) := by
  dsimp only [ex1Basis0]; rw [coe_stdSubmoduleOrthonormalBasis]; fin_cases i <;> rfl

private def ex1Vec1Val : Fin 2 → (AmbCplx (Fin 3)).chain 1
  | 0 => eSingle (cellOf ({0, 1} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1
  | 1 => (1 / √2) • (eSingle (cellOf ({0, 2} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1 -
      eSingle (cellOf ({1, 2} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1)
private def ex1Vec1 : Fin 2 → (HypCplx hypergraphEx1).chain 1
  | 0 => ⟨ex1Vec1Val 0, (hypergraphEx1_chain_one_iff _).mpr (by
      simp [ex1Vec1Val, cell_ne_of_ne (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}),
        cell_ne_of_ne (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 1})])⟩
  | 1 => ⟨ex1Vec1Val 1, (hypergraphEx1_chain_one_iff _).mpr (by
      simp [ex1Vec1Val, cell_ne_of_ne (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2}),
        cell_ne_of_ne (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 2})])⟩
/-- Standard orthonormal basis `{ {0,1}, (1/√2)({0,2} - {1,2}) }` of `Inf_1(hypergraphEx1; ℝ)`. -/
def ex1Basis1 : OrthonormalBasis (Fin 2) ℝ ((HypCplx hypergraphEx1).chain 1) :=
  OrthonormalBasis.mk (v := ex1Vec1)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hnz : √2 ≠ 0 := by positivity
      change ⟪(ex1Vec1 i).1, (ex1Vec1 j).1⟫_ℝ = if i = j then 1 else 0
      fin_cases i <;> fin_cases j
      · simp [ex1Vec1, ex1Vec1Val]
      · simp [ex1Vec1, ex1Vec1Val, real_inner_smul_right, inner_sub_right, inner_single_cell,
          show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
          show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide]
      · simp [ex1Vec1, ex1Vec1Val, real_inner_smul_left, inner_sub_left, inner_single_cell,
          show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
          show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide]
      · simp only [ex1Vec1, ex1Vec1Val, real_inner_smul_left, real_inner_smul_right,
          inner_sub_left, inner_sub_right, inner_single_cell,
          show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide,
          show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide, ite_true, ite_false]
        field_simp; linarith [hsq])
    (fun x _ ↦ by
      have hx_eq : x = x.1 (cellOf {0, 1} (by decide)) • ex1Vec1 0 +
          (√2 * x.1 (cellOf {0, 2} (by decide))) • ex1Vec1 1 := by
        apply Subtype.ext; ext c
        have h12 := eq_neg_of_add_eq_zero_right ((hypergraphEx1_chain_one_iff x.1).mp x.2)
        have hsq : √2 ≠ 0 := by positivity
        change x.1.ofLp c = (x.1 _ • (ex1Vec1 0).1 + (√2 * x.1 _) • (ex1Vec1 1).1).ofLp c
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        rcases fin3_one_eq c with rfl | rfl | rfl
        · simp [ex1Vec1, ex1Vec1Val,
            cell_ne_of_ne (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0, 2}),
            cell_ne_of_ne (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2})]
        · simp [ex1Vec1, ex1Vec1Val,
            cell_ne_of_ne (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}),
            cell_ne_of_ne (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2})]; field_simp
        · simp [ex1Vec1, ex1Vec1Val, h12,
            cell_ne_of_ne (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 1}),
            cell_ne_of_ne (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 2})]; field_simp
      rw [hx_eq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
@[simp] theorem coe_ex1Basis1_apply (i : Fin 2) : ((ex1Basis1 i).1 : (AmbCplx (Fin 3)).chain 1) =
    match i with
    | 0 => eSingle (cellOf ({0, 1} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1
    | 1 => (1 / √2) •
        (eSingle (cellOf ({0, 2} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1 -
          eSingle (cellOf ({1, 2} : Finset (Fin 3)) (Finset.card_pair (by decide))) 1) := by
  have h : ex1Basis1 i = ex1Vec1 i := by simp [ex1Basis1]
  rw [h]; fin_cases i <;> rfl

/-- Standard orthonormal basis `{ {0,1,2} }` of `Inf_2(hypergraphEx1; ℝ)`. -/
def ex1Basis2 : OrthonormalBasis (Fin 1) ℝ ((HypCplx hypergraphEx1).chain 2) :=
  stdSubmoduleOrthonormalBasis hypergraphEx1 2 ![cellOf {0, 1, 2} (by decide)]
    (fun i j _ ↦ Subsingleton.elim i j)
    (fun x ↦ ⟨fun _ c hc ↦ absurd ⟨0, (fin3_two_eq c).symm⟩ hc,
      fun _ ↦ hypergraphEx1_chain_two_iff x⟩)
@[simp] theorem coe_ex1Basis2_apply (i : Fin 1) : ((ex1Basis2 i).1 : (AmbCplx (Fin 3)).chain 2) =
    eSingle (cellOf ({0, 1, 2} : Finset (Fin 3)) (by decide)) (1 : ℝ) := by
  dsimp only [ex1Basis2]; rw [coe_stdSubmoduleOrthonormalBasis]; fin_cases i; rfl
/-- Chain-space dimensions of `hypergraphEx1` in every degree: `2, 2, 1` and `0` for `p ≥ 3`. -/
theorem hypergraphEx1_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((HypCplx hypergraphEx1).chain p) =
      match p with | 0 => 2 | 1 => 2 | 2 => 1 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis ex1Basis0.toBasis).trans (Fintype.card_fin 2)
  | 1 => (Module.finrank_eq_card_basis ex1Basis1.toBasis).trans (Fintype.card_fin 2)
  | 2 => (Module.finrank_eq_card_basis ex1Basis2.toBasis).trans (Fintype.card_fin 1)
  | n + 3 =>
      (Module.finrank_eq_card_basis (basisGeThreeOfCardLe ex1Edges (by decide) n).toBasis).trans
        (Fintype.card_fin 0)

/-- Explicit `2 × 2` boundary matrix `B_1` of `hypergraphEx1`. -/
@[expose] def ex1BoundaryMatrix1 : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -(1 / √2), 1 / √2]
/-- Explicit `1 × 2` boundary matrix `B_2` of `hypergraphEx1`. -/
@[expose] def ex1BoundaryMatrix2 : Matrix (Fin 1) (Fin 2) ℝ := !![1, -√2]
/-- `B_1` agrees with `leftBoundaryMatrix ((hypergraphHilbertComplex hypergraphEx1).d 0)`. -/
theorem leftBoundaryMatrix_hypergraphEx1_d_zero :
    leftBMat ((HypCplx hypergraphEx1).d 0) ex1Basis1 ex1Basis0 = ex1BoundaryMatrix1 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbCplx (Fin 3)).d 0 (ex1Basis1 i).1, (ex1Basis0 k).1⟫_ℝ = _
  rw [coe_ex1Basis1_apply, coe_ex1Basis0_apply]; fin_cases i <;> fin_cases k <;>
    (dsimp only; try rw [map_smul, map_sub, inner_smul_left, inner_sub_left]) <;>
    simp only [inner_ambient_d_zero_pair_singleton (by decide : (0 : Fin 3) < 1),
      inner_ambient_d_zero_pair_singleton (by decide : (0 : Fin 3) < 2),
      inner_ambient_d_zero_pair_singleton (by decide : (1 : Fin 3) < 2)] <;>
    simp [ex1BoundaryMatrix1]
/-- `B_2` agrees with `leftBoundaryMatrix ((hypergraphHilbertComplex hypergraphEx1).d 1)`. -/
theorem leftBoundaryMatrix_hypergraphEx1_d_one :
    leftBMat ((HypCplx hypergraphEx1).d 1) ex1Basis2 ex1Basis1 = ex1BoundaryMatrix2 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbCplx (Fin 3)).d 1 (ex1Basis2 i).1, (ex1Basis1 k).1⟫_ℝ = _
  rw [coe_ex1Basis2_apply, coe_ex1Basis1_apply]; fin_cases i; fin_cases k
  · dsimp only; simp only [inner_ambient_d_one_triple_pair (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < 2), show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide, ite_true, ite_false]
    simp [ex1BoundaryMatrix2]
  · dsimp only; rw [inner_smul_right, inner_sub_right]
    simp only [inner_ambient_d_one_triple_pair (by decide : (0 : Fin 3) < 1)
        (by decide : (1 : Fin 3) < 2), show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {1, 2} by decide,
      show ({0, 2} : Finset (Fin 3)) ≠ {1, 2} by decide, ite_true, ite_false]
    simp [ex1BoundaryMatrix2]; field_simp; linarith [hsq]

/-- Explicit `2 × 2` matrix `L_0` of `hypergraphLaplacian hypergraphEx1 0`. -/
@[expose] def ex1LaplacianMatrix0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 2, -(3 / 2); -(3 / 2), 3 / 2]
/-- Explicit `2 × 2` matrix `L_1` of `hypergraphLaplacian hypergraphEx1 1`. -/
@[expose] def ex1LaplacianMatrix1 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 3]
/-- Explicit `1 × 1` matrix `L_2` of `hypergraphLaplacian hypergraphEx1 2`. -/
@[expose] def ex1LaplacianMatrix2 : Matrix (Fin 1) (Fin 1) ℝ := !![3]
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx1 0` is `ex1LaplacianMatrix0`. -/
theorem toMatrix_hypergraphEx1_laplacian_zero :
    (hypLap hypergraphEx1 0).toLinearMap.toMatrix ex1Basis0.toBasis ex1Basis0.toBasis =
      ex1LaplacianMatrix0 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  rw [toMatrix_hypergraphLaplacian_zero hypergraphEx1 ex1Basis0 ex1Basis1,
    leftBoundaryMatrix_hypergraphEx1_d_zero]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    (simp [ex1BoundaryMatrix1, ex1LaplacianMatrix0]; field_simp; linarith [hsq])
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx1 1` is `ex1LaplacianMatrix1`. -/
theorem toMatrix_hypergraphEx1_laplacian_one :
    (hypLap hypergraphEx1 1).toLinearMap.toMatrix ex1Basis1.toBasis ex1Basis1.toBasis =
      ex1LaplacianMatrix1 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  rw [toMatrix_hypergraphLaplacian_succ hypergraphEx1 0 ex1Basis0 ex1Basis1 ex1Basis2,
    leftBoundaryMatrix_hypergraphEx1_d_zero, leftBoundaryMatrix_hypergraphEx1_d_one]
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    first | (simp [ex1BoundaryMatrix1, ex1BoundaryMatrix2, ex1LaplacianMatrix1]; norm_num; done)
          | (simp [ex1BoundaryMatrix1, ex1BoundaryMatrix2, ex1LaplacianMatrix1]
             field_simp; linarith [hsq])
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx1 2` is `ex1LaplacianMatrix2`. -/
theorem toMatrix_hypergraphEx1_laplacian_two :
    (hypLap hypergraphEx1 2).toLinearMap.toMatrix ex1Basis2.toBasis ex1Basis2.toBasis =
      ex1LaplacianMatrix2 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [toMatrix_hypergraphLaplacian_succ hypergraphEx1 1 ex1Basis1 ex1Basis2
      (basisGeThreeOfCardLe ex1Edges (by decide) 0), leftBoundaryMatrix_hypergraphEx1_d_one]
  have hz : leftBMat ((HypCplx hypergraphEx1).d 2)
      (basisGeThreeOfCardLe ex1Edges (by decide) 0) ex1Basis2 = 0 := by ext i; exact Fin.elim0 i
  rw [hz, Matrix.transpose_zero, Matrix.mul_zero, zero_add]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i; fin_cases j
  simp [ex1BoundaryMatrix2, ex1LaplacianMatrix2]; linarith [hsq]
/-- `ex1LaplacianMatrix0` is Hermitian. -/
theorem isHermitian_ex1LaplacianMatrix0 : ex1LaplacianMatrix0.IsHermitian :=
  toMatrix_hypergraphEx1_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 ex1Basis0
/-- `ex1LaplacianMatrix1` is Hermitian. -/
theorem isHermitian_ex1LaplacianMatrix1 : ex1LaplacianMatrix1.IsHermitian :=
  toMatrix_hypergraphEx1_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 ex1Basis1
/-- `ex1LaplacianMatrix2` is Hermitian. -/
theorem isHermitian_ex1LaplacianMatrix2 : ex1LaplacianMatrix2.IsHermitian :=
  toMatrix_hypergraphEx1_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 ex1Basis2

/-- Degree-`0` Laplacian spectrum `{0, 3}` and `0`-th Betti number `1` of `hypergraphEx1`. -/
theorem hypergraphEx1_spectrum_zero :
    (∀ i, isHermitian_ex1LaplacianMatrix0.eigenvalues₀ i =
        ![3, 0] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx1 0) (isSymLap hypergraphEx1 0) k =
        ![0, 3] (Fin.cast (hypergraphEx1_finrank_chain 0) k)) ∧
      (hypergraphBetti hypergraphEx1 ℝ 0 = 1 ∧ (HypCplx hypergraphEx1).bettiNumber 0 = 1) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx1 0 2 ex1Basis0
    toMatrix_hypergraphEx1_laplacian_zero isHermitian_ex1LaplacianMatrix0 ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact vec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (antitone_fin_succ fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        first | (simp [ex1LaplacianMatrix0]; done) | (simp [ex1LaplacianMatrix0]; linarith))
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 3] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
/-- Degree-`1` Laplacian spectrum `{3, 3}` and `1`-st Betti number `0` of `hypergraphEx1`. -/
theorem hypergraphEx1_spectrum_one :
    (∀ i, isHermitian_ex1LaplacianMatrix1.eigenvalues₀ i =
        ![3, 3] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx1 1) (isSymLap hypergraphEx1 1) k =
        ![3, 3] (Fin.cast (hypergraphEx1_finrank_chain 1) k)) ∧
      (hypergraphBetti hypergraphEx1 ℝ 1 = 0 ∧ (HypCplx hypergraphEx1).bettiNumber 1 = 0) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx1 1 2 ex1Basis1
    toMatrix_hypergraphEx1_laplacian_one isHermitian_ex1LaplacianMatrix1 ![![1, 0], ![0, 1]]
    (fun i ↦ by
      fin_cases i
      exacts [vec_ne_zero (k := 0) (by norm_num), vec_ne_zero (k := 1) (by norm_num)])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (antitone_fin_succ fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by ext k; fin_cases i <;> fin_cases k <;>
      simp [ex1LaplacianMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    0 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![3, 3] : Fin 2 → ℝ) i = 0) = ∅ from by
      ext i; fin_cases i <;> simp, Finset.card_empty])
/-- Degree-`2` Laplacian spectrum `{3}` and `2`-nd Betti number `0` of `hypergraphEx1`. -/
theorem hypergraphEx1_spectrum_two :
    (∀ i, isHermitian_ex1LaplacianMatrix2.eigenvalues₀ i =
        ![3] (Fin.cast (Fintype.card_fin 1) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx1 2) (isSymLap hypergraphEx1 2) k =
        ![3] (Fin.cast (hypergraphEx1_finrank_chain 2) k)) ∧
      (hypergraphBetti hypergraphEx1 ℝ 2 = 0 ∧ (HypCplx hypergraphEx1).bettiNumber 2 = 0) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx1 2 1 ex1Basis2
    toMatrix_hypergraphEx1_laplacian_two isHermitian_ex1LaplacianMatrix2 ![![1]]
    (fun i ↦ by fin_cases i; exact vec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by fin_cases i; fin_cases j; omega)
    (antitone_fin_succ fun i ↦ Fin.elim0 i) (fun i ↦ by fin_cases i; rfl)
    (fun i ↦ by
      ext k; fin_cases i; fin_cases k; simp [ex1LaplacianMatrix2, Matrix.mulVec, dotProduct])
    0 (by rw [show (Finset.univ.filter fun i : Fin 1 ↦ (![3] : Fin 1 → ℝ) i = 0) = ∅ from by
      ext i; fin_cases i; simp, Finset.card_empty])
end Example1

/-! ### 3. Second worked hypergraph example (`Fin 6`) -/

section Example2
/-- Edge family of the six-vertex hypergraph example on `Fin 6`. -/
@[expose] def ex2Edges : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4},
   {0, 1, 2}, {0, 1, 5}, {1, 2, 4}, {2, 3, 4}}
/-- The six-vertex hypergraph on `Fin 6`. -/
def hypergraphEx2 : _root_.Hypergraph (Fin 6) := hypergraphOfFinsets ex2Edges
/-- Vertex set of `hypergraphEx2` is `Set.univ`. -/
theorem hypergraphEx2_vertexSet : V(hypergraphEx2) = Set.univ := by rfl
/-- Edge membership characterization of `hypergraphEx2`. -/
@[simp] theorem mem_hypergraphEx2_edgeSet (s : Finset (Fin 6)) :
    (s : Set (Fin 6)) ∈ E(hypergraphEx2) ↔ s ∈ ex2Edges := mem_hypergraphOfFinsets_edgeSet _ s

private def ex2Inf0Verts : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
private def ex2Inf1Pairs : Fin 6 → Fin 6 × Fin 6 :=
  ![(1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4)]
private def ex2Inf2Triples : Fin 2 → Fin 6 × Fin 6 × Fin 6 := ![(1, 2, 4), (2, 3, 4)]
private def ex2Inf0Cells : Fin 5 → AmbientHyperedge (Fin 6) 0 := fun i ↦
  cellOf {ex2Inf0Verts i} (Finset.card_singleton _)
private def ex2Inf1Cells : Fin 6 → AmbientHyperedge (Fin 6) 1 := fun i ↦
  cellOf {(ex2Inf1Pairs i).1, (ex2Inf1Pairs i).2} (Finset.card_pair (by fin_cases i <;> decide))
private def ex2Inf2Cells : Fin 2 → AmbientHyperedge (Fin 6) 2 := fun i ↦
  cellOf {(ex2Inf2Triples i).1, (ex2Inf2Triples i).2.1, (ex2Inf2Triples i).2.2}
    (by fin_cases i <;> decide)
private theorem ex2Inf0Cells_inj : ∀ i j, ex2Inf0Cells i = ex2Inf0Cells j → i = j :=
  fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (cell_ne_of_ne (by decide))
private theorem ex2Inf1Cells_inj : ∀ i j, ex2Inf1Cells i = ex2Inf1Cells j → i = j :=
  fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (cell_ne_of_ne (by decide))
private theorem ex2Inf2Cells_inj : ∀ i j, ex2Inf2Cells i = ex2Inf2Cells j → i = j :=
  fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (cell_ne_of_ne (by decide))
private theorem ex2_S1_iff_range (c : AmbientHyperedge (Fin 6) 1) :
    c.1.1 ∈ ({{1, 2}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}} : Finset (Finset (Fin 6))) ↔
      c ∈ Set.range ex2Inf1Cells := by
  refine ⟨fun hcS ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;> decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
  rcases hcS with h | h | h | h | h | h
  exacts [⟨0, cell_ext h.symm⟩, ⟨1, cell_ext h.symm⟩, ⟨2, cell_ext h.symm⟩,
    ⟨3, cell_ext h.symm⟩, ⟨4, cell_ext h.symm⟩, ⟨5, cell_ext h.symm⟩]
private theorem ex2_S2_iff_range (c : AmbientHyperedge (Fin 6) 2) :
    c.1.1 ∈ ({{1, 2, 4}, {2, 3, 4}} : Finset (Finset (Fin 6))) ↔ c ∈ Set.range ex2Inf2Cells := by
  refine ⟨fun hcS ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;> decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcS; rcases hcS with h | h
  exacts [⟨0, cell_ext h.symm⟩, ⟨1, cell_ext h.symm⟩]

/-- Characterization of degree-`0` infimum chains of `hypergraphEx2`: `{0}` vanishes. -/
theorem hypergraphEx2_chain_zero_iff (x : (AmbCplx (Fin 6)).chain 0) :
    x ∈ InfSub hypergraphEx2 0 ↔ x (cellOf {0} (by decide)) = 0 := by
  change x ∈ InfSub (hypergraphOfFinsets ex2Edges) 0 ↔ _; rw [mem_infSub_zero_iff]
  refine ⟨fun h ↦ h _ (by decide), fun hx c hc ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.2; rw [ha] at hc
  rw [show c = cellOf {a} (Finset.card_singleton a) from cell_ext ha]; fin_cases a
  exacts [hx, absurd (by decide) hc, absurd (by decide) hc, absurd (by decide) hc,
    absurd (by decide) hc, absurd (by decide) hc]
/-- Characterization of degree-`1` infimum chains of `hypergraphEx2`: `{0, 1}` drops out. -/
theorem hypergraphEx2_chain_one_iff (x : (AmbCplx (Fin 6)).chain 1) :
    x ∈ InfSub hypergraphEx2 1 ↔ ∀ c : AmbientHyperedge (Fin 6) 1,
      c.1.1 ∉ ({{1, 2}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}} : Finset (Finset (Fin 6))) →
        x c = 0 := by
  change x ∈ InfSub (hypergraphOfFinsets ex2Edges) 1 ↔ _
  let S1 : Finset (Finset (Fin 6)) := {{1, 2}, {1, 4}, {2, 3}, {2, 4}, {2, 5}, {3, 4}}
  let c01 : AmbientHyperedge (Fin 6) 1 := cellOf {0, 1} (by decide)
  let v0 : AmbientHyperedge (Fin 6) 0 := cellOf {0} (by decide)
  have hmem1 : ∀ s ∈ ex2Edges, s.card = 2 → s = {0, 1} ∨ s ∈ S1 := by decide
  refine ⟨fun hx c hcS ↦ ?_, fun hxS ↦ mem_infSubmodule_of_powersetCard ex2Inf1Cells
    ex2Inf1Cells_inj (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun c hc ↦ hxS c (mt (ex2_S1_iff_range c).mp hc))⟩
  by_cases hcE : c.1.1 ∈ ex2Edges
  · rw [show c = c01 from cell_ext ((hmem1 c.1.1 hcE c.2).resolve_right hcS)]
    refine coord_eq_zero_of_unique_coboundary hx c01 v0 (by decide)
      (fun e heE hsub ↦ cell_ext <| (hmem1 e.1.1 heE e.2).resolve_right fun heS ↦
        (by decide : ∀ s ∈ S1, (0 : Fin 6) ∉ s) e.1.1 heS (hsub (by simp [v0]))) ?_
    rw [ambient_d_zero_pair_apply (V := Fin 6) (by decide : (0 : Fin 6) < 1)
      (hab_c := c01.2) (hv_c := v0.2)]; norm_num
  · exact ((mem_infSub_succ_iff ex2Edges 0 x).mp hx).1 c hcE
/-- In `hypergraphEx2`, `{0, 1}` drops out of `Inf_1(hypergraphEx2; ℝ)`. -/
theorem hypergraphEx2_chain_one_drop (x : (AmbCplx (Fin 6)).chain 1)
    (hx : x ∈ InfSub hypergraphEx2 1) : x (cellOf {0, 1} (by decide)) = 0 :=
  (hypergraphEx2_chain_one_iff x).mp hx _ (by decide)
/-- Degree-`2` infimum chains of `hypergraphEx2`: `{0, 1, 2}` and `{0, 1, 5}` drop out. -/
theorem hypergraphEx2_chain_two_iff (x : (AmbCplx (Fin 6)).chain 2) :
    x ∈ InfSub hypergraphEx2 2 ↔ ∀ c : AmbientHyperedge (Fin 6) 2,
      c.1.1 ∉ ({{1, 2, 4}, {2, 3, 4}} : Finset (Finset (Fin 6))) → x c = 0 := by
  change x ∈ InfSub (hypergraphOfFinsets ex2Edges) 2 ↔ _
  let S2 : Finset (Finset (Fin 6)) := {{1, 2, 4}, {2, 3, 4}}
  let c012 : AmbientHyperedge (Fin 6) 2 := cellOf {0, 1, 2} (by decide)
  let c015 : AmbientHyperedge (Fin 6) 2 := cellOf {0, 1, 5} (by decide)
  let d02 : AmbientHyperedge (Fin 6) 1 := cellOf {0, 2} (by decide)
  let d15 : AmbientHyperedge (Fin 6) 1 := cellOf {1, 5} (by decide)
  have hmem2 : ∀ s ∈ ex2Edges, s.card = 3 → s = {0, 1, 2} ∨ s = {0, 1, 5} ∨ s ∈ S2 := by decide
  refine ⟨fun hx c hcS ↦ ?_, fun hxS ↦ mem_infSubmodule_of_powersetCard ex2Inf2Cells
    ex2Inf2Cells_inj (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun c hc ↦ hxS c (mt (ex2_S2_iff_range c).mp hc))⟩
  by_cases hcE : c.1.1 ∈ ex2Edges
  · rcases hmem2 c.1.1 hcE c.2 with h012 | h015 | hcS'
    · rw [show c = c012 from cell_ext h012]
      refine coord_eq_zero_of_unique_coboundary hx c012 d02 (by decide) (fun e heE hsub ↦
        cell_ext <| (by decide : ∀ s ∈ ex2Edges, s.card = 3 → ({0, 2} : Finset (Fin 6)) ⊆ s →
          s = {0, 1, 2}) e.1.1 heE e.2 (by simpa [d02] using hsub)) ?_
      rw [ambient_d_one_triple_apply (V := Fin 6) (by decide : (0 : Fin 6) < 1)
        (by decide : (1 : Fin 6) < 2) (habd_c := c012.2) (huv_c := d02.2)]
      simp [show ({1, 2} : Finset (Fin 6)) ≠ {0, 2} by decide,
        show ({0, 1} : Finset (Fin 6)) ≠ {0, 2} by decide]
    · rw [show c = c015 from cell_ext h015]
      refine coord_eq_zero_of_unique_coboundary hx c015 d15 (by decide) (fun e heE hsub ↦
        cell_ext <| (by decide : ∀ s ∈ ex2Edges, s.card = 3 → ({1, 5} : Finset (Fin 6)) ⊆ s →
          s = {0, 1, 5}) e.1.1 heE e.2 (by simpa [d15] using hsub)) ?_
      rw [ambient_d_one_triple_apply (V := Fin 6) (by decide : (0 : Fin 6) < 1)
        (by decide : (1 : Fin 6) < 5) (habd_c := c015.2) (huv_c := d15.2)]
      simp [show ({0, 5} : Finset (Fin 6)) ≠ {1, 5} by decide,
        show ({0, 1} : Finset (Fin 6)) ≠ {1, 5} by decide]
    · exact absurd hcS' hcS
  · exact ((mem_infSub_succ_iff ex2Edges 1 x).mp hx).1 c hcE
/-- In `hypergraphEx2`, `{0, 1, 2}` and `{0, 1, 5}` drop out of `Inf_2(hypergraphEx2; ℝ)`. -/
theorem hypergraphEx2_chain_two_drop (x : (AmbCplx (Fin 6)).chain 2)
    (hx : x ∈ InfSub hypergraphEx2 2) :
    x (cellOf {0, 1, 2} (by decide)) = 0 ∧ x (cellOf {0, 1, 5} (by decide)) = 0 :=
  ⟨(hypergraphEx2_chain_two_iff x).mp hx _ (by decide),
    (hypergraphEx2_chain_two_iff x).mp hx _ (by decide)⟩
/-- In degrees `p ≥ 3`, the infimum submodule of `hypergraphEx2` is `⊥`. -/
theorem hypergraphEx2_chain_ge_three_eq_bot (n : ℕ) : InfSub hypergraphEx2 (n + 3) = ⊥ :=
  infSub_eq_bot_of_card_le ex2Edges fun s hs ↦
    ((by decide : ∀ t ∈ ex2Edges, t.card ≤ 3) s hs).trans (by omega)

/-- Standard orthonormal basis `{{1}, {2}, {3}, {4}, {5}}` of `Inf_0(hypergraphEx2; ℝ)`. -/
def ex2Basis0 : OrthonormalBasis (Fin 5) ℝ ((HypCplx hypergraphEx2).chain 0) :=
  stdSubmoduleOrthonormalBasis hypergraphEx2 0 ex2Inf0Cells ex2Inf0Cells_inj
    (fun x ↦ (hypergraphEx2_chain_zero_iff x).trans ⟨fun h c hc ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.2
      rw [show c = cellOf {a} (Finset.card_singleton a) from cell_ext ha] at hc ⊢; fin_cases a
      exacts [h, absurd ⟨0, rfl⟩ hc, absurd ⟨1, rfl⟩ hc, absurd ⟨2, rfl⟩ hc,
        absurd ⟨3, rfl⟩ hc, absurd ⟨4, rfl⟩ hc],
      fun h ↦ h _ fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact cell_ne_of_ne (by decide) hi⟩)
/-- Standard orthonormal basis `{{1,2}, {1,4}, {2,3}, {2,4}, {2,5}, {3,4}}` of `Inf_1`. -/
def ex2Basis1 : OrthonormalBasis (Fin 6) ℝ ((HypCplx hypergraphEx2).chain 1) :=
  stdSubmoduleOrthonormalBasis hypergraphEx2 1 ex2Inf1Cells ex2Inf1Cells_inj
    (fun x ↦ (hypergraphEx2_chain_one_iff x).trans
      ⟨fun h c hc ↦ h c (mt (ex2_S1_iff_range c).mp hc),
        fun h c hc ↦ h c (mt (ex2_S1_iff_range c).mpr hc)⟩)
/-- Standard orthonormal basis `{{1,2,4}, {2,3,4}}` of `Inf_2(hypergraphEx2; ℝ)`. -/
def ex2Basis2 : OrthonormalBasis (Fin 2) ℝ ((HypCplx hypergraphEx2).chain 2) :=
  stdSubmoduleOrthonormalBasis hypergraphEx2 2 ex2Inf2Cells ex2Inf2Cells_inj
    (fun x ↦ (hypergraphEx2_chain_two_iff x).trans
      ⟨fun h c hc ↦ h c (mt (ex2_S2_iff_range c).mp hc),
        fun h c hc ↦ h c (mt (ex2_S2_iff_range c).mpr hc)⟩)
@[simp] theorem coe_ex2Basis0_apply (i : Fin 5) : ((ex2Basis0 i).1 : (AmbCplx (Fin 6)).chain 0) =
    eSingle (cellOf {(![(1 : Fin 6), 2, 3, 4, 5] : Fin 5 → Fin 6) i}
      (Finset.card_singleton _)) 1 := by
  dsimp only [ex2Basis0]; rw [coe_stdSubmoduleOrthonormalBasis]; fin_cases i <;> rfl
@[simp] theorem coe_ex2Basis1_apply (i : Fin 6) : ((ex2Basis1 i).1 : (AmbCplx (Fin 6)).chain 1) =
    let p := (![(1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4)] : Fin 6 → Fin 6 × Fin 6) i
    eSingle (cellOf {p.1, p.2} (Finset.card_pair (by fin_cases i <;> decide))) 1 := by
  dsimp only [ex2Basis1]; rw [coe_stdSubmoduleOrthonormalBasis]; fin_cases i <;> rfl
@[simp] theorem coe_ex2Basis2_apply (i : Fin 2) : ((ex2Basis2 i).1 : (AmbCplx (Fin 6)).chain 2) =
    let t := (![(1, 2, 4), (2, 3, 4)] : Fin 2 → Fin 6 × Fin 6 × Fin 6) i
    eSingle (cellOf {t.1, t.2.1, t.2.2} (by fin_cases i <;> decide)) 1 := by
  dsimp only [ex2Basis2]; rw [coe_stdSubmoduleOrthonormalBasis]; fin_cases i <;> rfl
/-- Chain-space dimensions of `hypergraphEx2` in every degree: `5, 6, 2` and `0` for `p ≥ 3`. -/
theorem hypergraphEx2_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((HypCplx hypergraphEx2).chain p) =
      match p with | 0 => 5 | 1 => 6 | 2 => 2 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis ex2Basis0.toBasis).trans (Fintype.card_fin 5)
  | 1 => (Module.finrank_eq_card_basis ex2Basis1.toBasis).trans (Fintype.card_fin 6)
  | 2 => (Module.finrank_eq_card_basis ex2Basis2.toBasis).trans (Fintype.card_fin 2)
  | n + 3 =>
      (Module.finrank_eq_card_basis (basisGeThreeOfCardLe ex2Edges (by decide) n).toBasis).trans
        (Fintype.card_fin 0)

/-- Explicit `6 × 5` boundary matrix `B_1` of `hypergraphEx2`. -/
@[expose] def ex2BoundaryMatrix1 : Matrix (Fin 6) (Fin 5) ℝ :=
  !![-1, 1, 0, 0, 0; -1, 0, 0, 1, 0; 0, -1, 1, 0, 0;
     0, -1, 0, 1, 0; 0, -1, 0, 0, 1; 0, 0, -1, 1, 0]
/-- Explicit `2 × 6` boundary matrix `B_2` of `hypergraphEx2`. -/
@[expose] def ex2BoundaryMatrix2 : Matrix (Fin 2) (Fin 6) ℝ :=
  !![1, -1, 0, 1, 0, 0; 0, 0, 1, -1, 0, 1]
/-- `B_1` agrees with `leftBoundaryMatrix ((hypergraphHilbertComplex hypergraphEx2).d 0)`. -/
theorem leftBoundaryMatrix_hypergraphEx2_d_zero :
    leftBMat ((HypCplx hypergraphEx2).d 0) ex2Basis1 ex2Basis0 = ex2BoundaryMatrix1 := by
  have hlt : ∀ i : Fin 6, (ex2Inf1Pairs i).1 < (ex2Inf1Pairs i).2 :=
    fun i ↦ by fin_cases i <;> decide
  have hentry : ∀ (i : Fin 6) (k : Fin 5),
      (if (ex2Inf1Pairs i).2 = ex2Inf0Verts k then (1 : ℤ) else 0) -
        (if (ex2Inf1Pairs i).1 = ex2Inf0Verts k then 1 else 0) =
      !![(-1 : ℤ), 1, 0, 0, 0; -1, 0, 0, 1, 0; 0, -1, 1, 0, 0;
         0, -1, 0, 1, 0; 0, -1, 0, 0, 1; 0, 0, -1, 1, 0] i k :=
    fun i k ↦ by fin_cases i <;> fin_cases k <;> decide
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbCplx (Fin 6)).d 0 (ex2Basis1 i).1, (ex2Basis0 k).1⟫_ℝ = _
  rw [coe_ex2Basis1_apply, coe_ex2Basis0_apply]
  have hinner := inner_ambient_d_zero_pair_singleton (V := Fin 6) (hlt i)
    (hab_c := Finset.card_pair (hlt i).ne) (hv_c := Finset.card_singleton (ex2Inf0Verts k))
  change ⟪(AmbCplx (Fin 6)).d 0 (eSingle (cellOf {(ex2Inf1Pairs i).1, (ex2Inf1Pairs i).2} _) 1),
      eSingle (cellOf {ex2Inf0Verts k} _) 1⟫_ℝ = _
  rw [hinner]; have hcast := congrArg (Int.cast : ℤ → ℝ) (hentry i k)
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] at hcast
  rw [hcast]; fin_cases i <;> fin_cases k <;> simp [ex2BoundaryMatrix1]
/-- `B_2` agrees with `leftBoundaryMatrix ((hypergraphHilbertComplex hypergraphEx2).d 1)`. -/
theorem leftBoundaryMatrix_hypergraphEx2_d_one :
    leftBMat ((HypCplx hypergraphEx2).d 1) ex2Basis2 ex2Basis1 = ex2BoundaryMatrix2 := by
  have hlt1 : ∀ i : Fin 2, (ex2Inf2Triples i).1 < (ex2Inf2Triples i).2.1 :=
    fun i ↦ by fin_cases i <;> decide
  have hlt2 : ∀ i : Fin 2, (ex2Inf2Triples i).2.1 < (ex2Inf2Triples i).2.2 :=
    fun i ↦ by fin_cases i <;> decide
  have hentry : ∀ (i : Fin 2) (k : Fin 6),
      (if ({(ex2Inf2Triples i).2.1, (ex2Inf2Triples i).2.2} : Finset (Fin 6)) =
          {(ex2Inf1Pairs k).1, (ex2Inf1Pairs k).2} then (1 : ℤ) else 0) -
        (if ({(ex2Inf2Triples i).1, (ex2Inf2Triples i).2.2} : Finset (Fin 6)) =
          {(ex2Inf1Pairs k).1, (ex2Inf1Pairs k).2} then 1 else 0) +
        (if ({(ex2Inf2Triples i).1, (ex2Inf2Triples i).2.1} : Finset (Fin 6)) =
          {(ex2Inf1Pairs k).1, (ex2Inf1Pairs k).2} then 1 else 0) =
      !![(1 : ℤ), -1, 0, 1, 0, 0; 0, 0, 1, -1, 0, 1] i k :=
    fun i k ↦ by fin_cases i <;> fin_cases k <;> decide
  have hlt_p : ∀ k : Fin 6, (ex2Inf1Pairs k).1 < (ex2Inf1Pairs k).2 :=
    fun k ↦ by fin_cases k <;> decide
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbCplx (Fin 6)).d 1 (ex2Basis2 i).1, (ex2Basis1 k).1⟫_ℝ = _
  rw [coe_ex2Basis2_apply, coe_ex2Basis1_apply]
  have hinner := inner_ambient_d_one_triple_pair (V := Fin 6) (hlt1 i) (hlt2 i)
    (habd_c := by fin_cases i <;> decide) (huv_c := Finset.card_pair (hlt_p k).ne)
  change ⟪(AmbCplx (Fin 6)).d 1 (eSingle (cellOf {(ex2Inf2Triples i).1, (ex2Inf2Triples i).2.1,
      (ex2Inf2Triples i).2.2} _) 1),
      eSingle (cellOf {(ex2Inf1Pairs k).1, (ex2Inf1Pairs k).2} _) 1⟫_ℝ = _
  rw [hinner]; have hcast := congrArg (Int.cast : ℤ → ℝ) (hentry i k)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] at hcast
  rw [hcast]; fin_cases i <;> fin_cases k <;> simp [ex2BoundaryMatrix2]

/-- Explicit `5 × 5` matrix `L_0` of `hypergraphLaplacian hypergraphEx2 0`. -/
@[expose] def ex2LaplacianMatrix0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![2, -1, 0, -1, 0; -1, 4, -1, -1, -1; 0, -1, 2, -1, 0; -1, -1, -1, 3, 0; 0, -1, 0, 0, 1]
/-- Explicit `6 × 6` matrix `L_1` of `hypergraphLaplacian hypergraphEx2 1`. -/
@[expose] def ex2LaplacianMatrix1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3, 0, -1, 0, -1, 0; 0, 3, 0, 0, 0, 1; -1, 0, 3, 0, 1, 0;
     0, 0, 0, 4, 1, 0; -1, 0, 1, 1, 2, 0; 0, 1, 0, 0, 0, 3]
/-- Explicit `2 × 2` matrix `L_2` of `hypergraphLaplacian hypergraphEx2 2`. -/
@[expose] def ex2LaplacianMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; -1, 3]
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx2 0` is `ex2LaplacianMatrix0`. -/
theorem toMatrix_hypergraphEx2_laplacian_zero :
    (hypLap hypergraphEx2 0).toLinearMap.toMatrix ex2Basis0.toBasis ex2Basis0.toBasis =
      ex2LaplacianMatrix0 := by
  rw [toMatrix_hypergraphLaplacian_zero hypergraphEx2 ex2Basis0 ex2Basis1,
    leftBoundaryMatrix_hypergraphEx2_d_zero]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;>
    first | (simp [ex2BoundaryMatrix1, ex2LaplacianMatrix0]; done)
          | (simp [ex2BoundaryMatrix1, ex2LaplacianMatrix0]; linarith)
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx2 1` is `ex2LaplacianMatrix1`. -/
theorem toMatrix_hypergraphEx2_laplacian_one :
    (hypLap hypergraphEx2 1).toLinearMap.toMatrix ex2Basis1.toBasis ex2Basis1.toBasis =
      ex2LaplacianMatrix1 := by
  rw [toMatrix_hypergraphLaplacian_succ hypergraphEx2 0 ex2Basis0 ex2Basis1 ex2Basis2,
    leftBoundaryMatrix_hypergraphEx2_d_zero, leftBoundaryMatrix_hypergraphEx2_d_one]
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;>
    first | (simp [ex2BoundaryMatrix1, ex2BoundaryMatrix2, ex2LaplacianMatrix1]; done)
          | (simp [ex2BoundaryMatrix1, ex2BoundaryMatrix2, ex2LaplacianMatrix1]; linarith)
/-- Orthonormal-basis matrix of `hypergraphLaplacian hypergraphEx2 2` is `ex2LaplacianMatrix2`. -/
theorem toMatrix_hypergraphEx2_laplacian_two :
    (hypLap hypergraphEx2 2).toLinearMap.toMatrix ex2Basis2.toBasis ex2Basis2.toBasis =
      ex2LaplacianMatrix2 := by
  rw [toMatrix_hypergraphLaplacian_succ hypergraphEx2 1 ex2Basis1 ex2Basis2
      (basisGeThreeOfCardLe ex2Edges (by decide) 0), leftBoundaryMatrix_hypergraphEx2_d_one]
  have hz : leftBMat ((HypCplx hypergraphEx2).d 2)
      (basisGeThreeOfCardLe ex2Edges (by decide) 0) ex2Basis2 = 0 := by ext i; exact Fin.elim0 i
  rw [hz, Matrix.transpose_zero, Matrix.mul_zero, zero_add]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;>
    first | (simp [ex2BoundaryMatrix2, ex2LaplacianMatrix2]; done)
          | (simp [ex2BoundaryMatrix2, ex2LaplacianMatrix2]; linarith)
/-- `ex2LaplacianMatrix0` is Hermitian. -/
theorem isHermitian_ex2LaplacianMatrix0 : ex2LaplacianMatrix0.IsHermitian :=
  toMatrix_hypergraphEx2_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 ex2Basis0
/-- `ex2LaplacianMatrix1` is Hermitian. -/
theorem isHermitian_ex2LaplacianMatrix1 : ex2LaplacianMatrix1.IsHermitian :=
  toMatrix_hypergraphEx2_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 ex2Basis1
/-- `ex2LaplacianMatrix2` is Hermitian. -/
theorem isHermitian_ex2LaplacianMatrix2 : ex2LaplacianMatrix2.IsHermitian :=
  toMatrix_hypergraphEx2_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 ex2Basis2

/-- Degree-`0` spectrum `{0, 1, 2, 4, 5}` and Betti number `β_0 = 1` of `hypergraphEx2`. -/
theorem hypergraphEx2_spectrum_zero :
    (∀ i, isHermitian_ex2LaplacianMatrix0.eigenvalues₀ i =
        ![5, 4, 2, 1, 0] (Fin.cast (Fintype.card_fin 5) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx2 0) (isSymLap hypergraphEx2 0) k =
        ![0, 1, 2, 4, 5] (Fin.cast (hypergraphEx2_finrank_chain 0) k)) ∧
      (hypergraphBetti hypergraphEx2 ℝ 0 = 1 ∧ (HypCplx hypergraphEx2).bettiNumber 0 = 1) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx2 0 5 ex2Basis0
    toMatrix_hypergraphEx2_laplacian_zero isHermitian_ex2LaplacianMatrix0
    ![![1, -4, 1, 1, 1], ![1, 0, 1, -2, 0], ![1, 0, -1, 0, 0],
      ![1, 0, 1, 1, -3], ![1, 1, 1, 1, 1]]
    (fun i ↦ by fin_cases i <;> exact vec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;>
      first | omega | (simp; done) | (simp; linarith))
    (antitone_fin_succ fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; fin_cases i <;> fin_cases k <;>
        first | (simp [ex2LaplacianMatrix0]; done) | (simp [ex2LaplacianMatrix0]; linarith))
    1 (by rw [show (Finset.univ.filter fun i : Fin 5 ↦ (![0, 1, 2, 4, 5] : Fin 5 → ℝ) i = 0) = {0}
      from by ext i; fin_cases i <;> simp, Finset.card_singleton])
/-- Degree-`1` spectrum `{1, 2, 2, 4, 4, 5}` and Betti number `β_1 = 0` of `hypergraphEx2`. -/
theorem hypergraphEx2_spectrum_one :
    (∀ i, isHermitian_ex2LaplacianMatrix1.eigenvalues₀ i =
        ![5, 4, 4, 2, 2, 1] (Fin.cast (Fintype.card_fin 6) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx2 1) (isSymLap hypergraphEx2 1) k =
        ![1, 2, 2, 4, 4, 5] (Fin.cast (hypergraphEx2_finrank_chain 1) k)) ∧
      (hypergraphBetti hypergraphEx2 ℝ 1 = 0 ∧ (HypCplx hypergraphEx2).bettiNumber 1 = 0) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx2 1 6 ex2Basis1
    toMatrix_hypergraphEx2_laplacian_one isHermitian_ex2LaplacianMatrix1
    ![![1, 0, -1, -1, -1, 0], ![0, 1, 0, 0, 0, 1], ![1, 0, -1, 2, 0, 0],
      ![0, 1, 0, 0, 0, -1], ![1, 0, 1, 0, 0, 0], ![1, 0, -1, -1, 3, 0]]
    (fun i ↦ by
      fin_cases i
      exacts [vec_ne_zero (k := 0) (by norm_num), vec_ne_zero (k := 1) (by norm_num),
        vec_ne_zero (k := 0) (by norm_num), vec_ne_zero (k := 1) (by norm_num),
        vec_ne_zero (k := 0) (by norm_num), vec_ne_zero (k := 0) (by norm_num)])
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_six]; fin_cases i <;> fin_cases j <;>
      first | omega | (simp; done) | (simp; linarith))
    (antitone_fin_succ fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; fin_cases i <;> fin_cases k <;>
        first | (simp [ex2LaplacianMatrix1]; done) | (simp [ex2LaplacianMatrix1]; linarith))
    0 (by rw [show (Finset.univ.filter fun i : Fin 6 ↦
        (![1, 2, 2, 4, 4, 5] : Fin 6 → ℝ) i = 0) = ∅
      from by ext i; fin_cases i <;> simp, Finset.card_empty])
/-- Degree-`2` spectrum `{2, 4}` and Betti number `β_2 = 0` of `hypergraphEx2`. -/
theorem hypergraphEx2_spectrum_two :
    (∀ i, isHermitian_ex2LaplacianMatrix2.eigenvalues₀ i =
        ![4, 2] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (hypLap hypergraphEx2 2) (isSymLap hypergraphEx2 2) k =
        ![2, 4] (Fin.cast (hypergraphEx2_finrank_chain 2) k)) ∧
      (hypergraphBetti hypergraphEx2 ℝ 2 = 0 ∧ (HypCplx hypergraphEx2).bettiNumber 2 = 0) :=
  spectral_betti_of_orthogonal_eigs hypergraphEx2 2 2 ex2Basis2
    toMatrix_hypergraphEx2_laplacian_two isHermitian_ex2LaplacianMatrix2 ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact vec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (antitone_fin_succ fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
                fin_cases i <;> fin_cases k <;> (simp [ex2LaplacianMatrix2]; linarith))
    0 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![2, 4] : Fin 2 → ℝ) i = 0) = ∅ from by
      ext i; fin_cases i <;> simp, Finset.card_empty])
/-- Smallest positive eigenvalues `λ_0 = 1`, `λ_1 = 1`, and `λ_2 = 2` of `hypergraphEx2`. -/
theorem hypergraphEx2_minPosEigenvalues :
    ascEig (hypLap hypergraphEx2 0) (isSymLap hypergraphEx2 0)
        ⟨1, by rw [hypergraphEx2_finrank_chain 0]; decide⟩ = 1 ∧
      ascEig (hypLap hypergraphEx2 1) (isSymLap hypergraphEx2 1)
        ⟨0, by rw [hypergraphEx2_finrank_chain 1]; decide⟩ = 1 ∧
      ascEig (hypLap hypergraphEx2 2) (isSymLap hypergraphEx2 2)
        ⟨0, by rw [hypergraphEx2_finrank_chain 2]; decide⟩ = 2 :=
  ⟨by rw [hypergraphEx2_spectrum_zero.2.1]; rfl, by rw [hypergraphEx2_spectrum_one.2.1]; rfl,
   by rw [hypergraphEx2_spectrum_two.2.1]; rfl⟩
end Example2
end Papers.arxiv_2304_00345
