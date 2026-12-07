module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth M. Mayer, Laura Cottatellucci,
   Robert Schober, "Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power
   Supply in an Indoor Space", arXiv:2307.02076 (v2), https://arxiv.org/abs/2307.02076, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3407861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Indoor Wireless Power Transfer System Model

Formalizes the three-dimensional cuboid room geometry, continuous two-dimensional ceiling transmit
aperture, one-dimensional continuous linear aperture, free-space line-of-sight (LoS) channel
model, normalized squared channel gain `f_{xyz}` and floor specialization `f_{xz}`, and the space
of transmit power distributions modeled as Borel probability measures equipped with the topology of
weak convergence (repairing the paper's `L²` formulation).

## Main declarations

* `Papers.arxiv_2307_02076.CuboidRoom`: three-dimensional cuboid room dimensions `L_x, L_y, L_z`.
* `Papers.arxiv_2307_02076.TransmitRectangle`: continuous ceiling transmit aperture
  `[-L_{a_x}/2, L_{a_x}/2] × [-L_{a_z}/2, L_{a_z}/2]` inside the room ceiling.
* `Papers.arxiv_2307_02076.LineSegmentAperture`: one-dimensional continuous transmit segment
  inside the ceiling aperture.
* `Papers.arxiv_2307_02076.txRxDist`, `losChannel`, `channelGainSq`, `floorKernel`: distance,
  complex baseband LoS channel, and squared normalized channel gains `f_{xyz}` and `f_{xz}`.
* `Papers.arxiv_2307_02076.rxPower`, `continuous_rxPower`, `convexComb`, `diracDist`,
  `omega_compact_and_convex`: expected received power functional `Φ_P`, weak continuity, convex
  combinations, Dirac atoms, and Lemma 1 compactness and convexity of `PowerDist`.
* `Papers.arxiv_2307_02076.floorKernel_le_channelGainSq`,
  `Papers.arxiv_2307_02076.rxPower_floor_le_rxPower`: monotonicity in vertical height `y`,
  establishing that worst-case received power over `y ∈ (0, L_y]` occurs at the floor `y = L_y`.
* `Papers.arxiv_2307_02076.sampleRoom`, `Papers.arxiv_2307_02076.sampleAperture`,
  `Papers.arxiv_2307_02076.sampleLineSegment`, `Papers.arxiv_2307_02076.sampleRxGrid`:
  concrete `2m × 2m × 2m` room non-vacuity instance with `@[simp]` coordinate API lemmas.

## Source correspondence

* `Text/System_Model.tex` (`arXiv:2307.02076v2`, Section II):
  environment, transmit antenna model, LoS channel eq. `(eq: LOS Channel)`, transmit signal and
  received power operator eqs. `(eq: TS1 TX Signal)`–`(eq: f_xyz)`.
* `Text/Methods.tex`: Lemma `\label{lemma: Omega set}` (repaired
  compactness and convexity on `ProbabilityMeasure`), Key Observation
  `\label{lemma: Restriction to necessary Locations}`.
* `Text/Appendix.tex`: Appendix A and
  Appendix C Lemma `\label{lemma: continuous J}`.

## Formalization Notes

* Lemma `\label{lemma: Omega set}` and Lemma `\label{lemma: continuous J}` state `Ω ⊂ L²` under
  the weak `L²` topology; here `Ω` is modeled as `MeasureTheory.ProbabilityMeasure` on the compact
  transmit aperture under weak convergence of probability measures (see `Errata.lean` and
  `README.md#formalization-notes`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_02076

/-! ### Room and Transmit Aperture Geometry -/

/-- Three-dimensional cuboid indoor room of width `L_x > 0`, height `L_y > 0`, and depth `L_z > 0`,
with coordinate origin at the center of the ceiling `y = 0` and floor at `y = L_y`. -/
@[ext]
structure CuboidRoom where
  /-- Room width along the `x`-axis (`L_x > 0`). -/
  Lx : ℝ
  /-- Room height along the `y`-axis (`L_y > 0`). -/
  Ly : ℝ
  /-- Room depth along the `z`-axis (`L_z > 0`). -/
  Lz : ℝ
  /-- Positivity of room width. -/
  hLx : 0 < Lx
  /-- Positivity of room height. -/
  hLy : 0 < Ly
  /-- Positivity of room depth. -/
  hLz : 0 < Lz

/-- Closed horizontal cross-section `[-L_x/2, L_x/2] × [-L_z/2, L_z/2]` of the cuboid room. -/
noncomputable def CuboidRoom.floorBox (room : CuboidRoom) : Set (ℝ × ℝ) :=
  Icc (-room.Lx / 2) (room.Lx / 2) ×ˢ Icc (-room.Lz / 2) (room.Lz / 2)

theorem CuboidRoom.floorBox_def (room : CuboidRoom) :
    room.floorBox = Icc (-room.Lx / 2) (room.Lx / 2) ×ˢ Icc (-room.Lz / 2) (room.Lz / 2) := by
  rw [floorBox]

@[simp]
theorem CuboidRoom.mem_floorBox (room : CuboidRoom) (p : ℝ × ℝ) :
    p ∈ room.floorBox ↔
      (-room.Lx / 2 ≤ p.1 ∧ p.1 ≤ room.Lx / 2) ∧ (-room.Lz / 2 ≤ p.2 ∧ p.2 ≤ room.Lz / 2) := by
  rw [floorBox_def, mem_prod, mem_Icc, mem_Icc]

theorem CuboidRoom.zero_mem_floorBox (room : CuboidRoom) : (0, 0) ∈ room.floorBox := by
  simp only [mem_floorBox]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [room.hLx, room.hLz]

/-- Continuous two-dimensional ceiling transmit aperture `X_a × Z_a ⊆ [-L_x/2, L_x/2] ×
[-L_z/2, L_z/2]` at ceiling plane `y = 0`, with positive side lengths `0 < L_{a_x} ≤ L_x` and
`0 < L_{a_z} ≤ L_z`. -/
@[ext]
structure TransmitRectangle (room : CuboidRoom) where
  /-- Aperture width along the `x`-axis (`0 < L_{a_x} ≤ L_x`). -/
  Lax : ℝ
  /-- Aperture depth along the `z`-axis (`0 < L_{a_z} ≤ L_z`). -/
  Laz : ℝ
  /-- Positivity of aperture width. -/
  hLax_pos : 0 < Lax
  /-- Aperture width fits inside room width. -/
  hLax_le : Lax ≤ room.Lx
  /-- Positivity of aperture depth. -/
  hLaz_pos : 0 < Laz
  /-- Aperture depth fits inside room depth. -/
  hLaz_le : Laz ≤ room.Lz

/-- Underlying compact subset `X_a × Z_a ⊂ ℝ × ℝ` of the ceiling transmit aperture. -/
noncomputable def TransmitRectangle.carrier {room : CuboidRoom}
    (tx : TransmitRectangle room) : Set (ℝ × ℝ) :=
  Icc (-tx.Lax / 2) (tx.Lax / 2) ×ˢ Icc (-tx.Laz / 2) (tx.Laz / 2)

theorem TransmitRectangle.carrier_def {room : CuboidRoom} (tx : TransmitRectangle room) :
    tx.carrier = Icc (-tx.Lax / 2) (tx.Lax / 2) ×ˢ Icc (-tx.Laz / 2) (tx.Laz / 2) := by
  rw [carrier]

@[simp]
theorem TransmitRectangle.mem_carrier {room : CuboidRoom} (tx : TransmitRectangle room)
    (a : ℝ × ℝ) :
    a ∈ tx.carrier ↔
      (-tx.Lax / 2 ≤ a.1 ∧ a.1 ≤ tx.Lax / 2) ∧ (-tx.Laz / 2 ≤ a.2 ∧ a.2 ≤ tx.Laz / 2) := by
  rw [carrier_def, mem_prod, mem_Icc, mem_Icc]

theorem TransmitRectangle.carrier_subset_floorBox {room : CuboidRoom}
    (tx : TransmitRectangle room) : tx.carrier ⊆ room.floorBox := by
  intro a ha
  simp only [mem_carrier] at ha
  simp only [CuboidRoom.mem_floorBox]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [tx.hLax_le, tx.hLaz_le]

theorem TransmitRectangle.zero_mem_carrier {room : CuboidRoom} (tx : TransmitRectangle room) :
    (0, 0) ∈ tx.carrier := by
  simp only [mem_carrier]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [tx.hLax_pos, tx.hLaz_pos]

theorem TransmitRectangle.isCompact_carrier {room : CuboidRoom}
    (tx : TransmitRectangle room) : IsCompact tx.carrier := by
  rw [carrier_def]
  exact isCompact_Icc.prod isCompact_Icc

theorem TransmitRectangle.isClosed_carrier {room : CuboidRoom}
    (tx : TransmitRectangle room) : IsClosed tx.carrier :=
  tx.isCompact_carrier.isClosed

instance TransmitRectangle.instCompactSpace {room : CuboidRoom} (tx : TransmitRectangle room) :
    CompactSpace tx.carrier :=
  isCompact_iff_compactSpace.mp tx.isCompact_carrier

instance TransmitRectangle.instNonempty {room : CuboidRoom} (tx : TransmitRectangle room) :
    Nonempty tx.carrier :=
  ⟨⟨(0, 0), tx.zero_mem_carrier⟩⟩

/-- One-dimensional continuous transmit antenna line segment `L_a` of positive length lying in the
ceiling aperture `tx.carrier`, parameterized linearly by `t ↦ base + t • dir` for `t ∈ [a, b]`. -/
@[ext]
structure LineSegmentAperture {room : CuboidRoom} (tx : TransmitRectangle room) where
  /-- Reference origin point on the ceiling plane `y = 0`. -/
  base : ℝ × ℝ
  /-- Nonzero direction vector along the segment. -/
  dir : ℝ × ℝ
  /-- Left parameter endpoint. -/
  a : ℝ
  /-- Right parameter endpoint. -/
  b : ℝ
  /-- Nondegeneracy of direction vector. -/
  hdir : dir ≠ 0
  /-- Positive parameter length (`a < b`). -/
  hab : a < b
  /-- Segment lies inside the ceiling transmit aperture. -/
  hmem : ∀ t ∈ Icc a b, base + t • dir ∈ tx.carrier

/-- Parameterized point on the 1D ceiling segment at parameter `t : ℝ`. -/
noncomputable def LineSegmentAperture.point {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (t : ℝ) : ℝ × ℝ :=
  seg.base + t • seg.dir

theorem LineSegmentAperture.point_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (t : ℝ) : seg.point t = seg.base + t • seg.dir := by
  rw [point]

@[simp]
theorem LineSegmentAperture.point_apply {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (t : ℝ) :
    seg.point t = (seg.base.1 + t * seg.dir.1, seg.base.2 + t * seg.dir.2) := by
  rw [point_def]
  ext <;> simp [smul_eq_mul]

/-- Inclusion of parameter `t ∈ Icc seg.a seg.b` into `tx.carrier`. -/
noncomputable def LineSegmentAperture.toCarrier {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (t : Icc seg.a seg.b) : tx.carrier :=
  ⟨seg.point t.1, by rw [seg.point_def]; exact seg.hmem t.1 t.2⟩

theorem LineSegmentAperture.toCarrier_val {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (t : Icc seg.a seg.b) :
    (seg.toCarrier t).1 = seg.point t.1 := by
  rw [toCarrier]

theorem LineSegmentAperture.continuous_toCarrier {room : CuboidRoom}
    {tx : TransmitRectangle room} (seg : LineSegmentAperture tx) :
    Continuous seg.toCarrier := by
  refine Continuous.subtype_mk ?_ _
  simp_rw [point_def]
  exact continuous_const.add (continuous_subtype_val.smul continuous_const)

theorem LineSegmentAperture.injective_point {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) : Function.Injective seg.point := by
  intro t₁ t₂ h
  rw [point_def, point_def] at h
  have hsub : (t₁ - t₂) • seg.dir = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  rcases smul_eq_zero.mp hsub with hzero | hdir
  · exact sub_eq_zero.mp hzero
  · exact False.elim (seg.hdir hdir)

/-! ### Line-of-Sight Channel Model and Kernel Functions -/

/-- Euclidean distance `D_{xyz}(a_x, a_z) = √((x - a_x)² + y² + (z - a_z)²)` between ceiling
radiating element `(a_x, 0, a_z)` and receiver `(x, y, z)`. -/
noncomputable def txRxDist (x y z : ℝ) (a : ℝ × ℝ) : ℝ :=
  Real.sqrt ((x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2)

theorem txRxDist_def (x y z : ℝ) (a : ℝ × ℝ) :
    txRxDist x y z a = Real.sqrt ((x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2) := by
  rw [txRxDist]

@[simp]
theorem txRxDist_sq (x y z : ℝ) (a : ℝ × ℝ) :
    (txRxDist x y z a) ^ 2 = (x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2 := by
  rw [txRxDist_def]
  exact Real.sq_sqrt (by positivity)

theorem txRxDist_pos {x y z : ℝ} (hy : 0 < y) (a : ℝ × ℝ) : 0 < txRxDist x y z a := by
  rw [txRxDist_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Free-space line-of-sight equivalent complex baseband channel `g_{xyz}(a_x, a_z)`. -/
noncomputable def losChannel (c lam x y z : ℝ) (a : ℝ × ℝ) : ℂ :=
  ((Real.sqrt c / txRxDist x y z a : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * txRxDist x y z a : ℝ) : ℂ))

theorem losChannel_def (c lam x y z : ℝ) (a : ℝ × ℝ) :
    losChannel c lam x y z a =
      ((Real.sqrt c / txRxDist x y z a : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi / lam * txRxDist x y z a : ℝ) : ℂ)) := by
  rw [losChannel]

/-- Squared normalized channel gain `f_{xyz}(a_x, a_z) = ((x - a_x)² + y² + (z - a_z)²)⁻¹`
proportional to `‖g_{xyz}(a_x, a_z)‖²`. -/
noncomputable def channelGainSq (x y z : ℝ) (a : ℝ × ℝ) : ℝ :=
  ((x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2)⁻¹

theorem channelGainSq_def (x y z : ℝ) (a : ℝ × ℝ) :
    channelGainSq x y z a = ((x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2)⁻¹ := by
  rw [channelGainSq]

theorem channelGainSq_eq_inv_sq_dist (x y z : ℝ) (a : ℝ × ℝ) :
    (1 / txRxDist x y z a) ^ 2 = channelGainSq x y z a := by
  rw [one_div, inv_pow, txRxDist_sq, channelGainSq_def]

theorem norm_sq_losChannel {c lam x y z : ℝ} (hc : 0 ≤ c) (a : ℝ × ℝ) :
    ‖losChannel c lam x y z a‖ ^ 2 = c * channelGainSq x y z a := by
  rw [losChannel_def, norm_mul, mul_pow]
  have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi / lam * txRxDist x y z a : ℝ) : ℂ))‖ =
      1 := by
    have hmul :
        -Complex.I * ((2 * Real.pi / lam * txRxDist x y z a : ℝ) : ℂ) =
          (-(2 * Real.pi / lam * txRxDist x y z a) : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt hc, txRxDist_sq, channelGainSq_def, div_eq_mul_inv]

theorem channelGainSq_pos {x y z : ℝ} (hy : 0 < y) (a : ℝ × ℝ) : 0 < channelGainSq x y z a := by
  rw [channelGainSq_def]
  positivity

theorem channelGainSq_le_inv_sq {x y z : ℝ} (hy : 0 < y) (a : ℝ × ℝ) :
    channelGainSq x y z a ≤ (y ^ 2)⁻¹ := by
  rw [channelGainSq_def]
  have h1 : 0 < y ^ 2 := by positivity
  have h2 : y ^ 2 ≤ (x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2 := by
    have hx : 0 ≤ (x - a.1) ^ 2 := sq_nonneg _
    have hz : 0 ≤ (z - a.2) ^ 2 := sq_nonneg _
    linarith
  exact (inv_le_inv₀ (by linarith) h1).mpr h2

theorem continuous_channelGainSq {x y z : ℝ} (hy : 0 < y) :
    Continuous (channelGainSq x y z) := by
  have h : channelGainSq x y z = fun a : ℝ × ℝ ↦ ((x - a.1) ^ 2 + y ^ 2 + (z - a.2) ^ 2)⁻¹ :=
    funext (channelGainSq_def x y z)
  rw [h]
  refine Continuous.inv₀ ?_ ?_
  · fun_prop
  · intro a
    positivity

/-- Floor-specialized normalized squared channel gain `f_{xz}(a_x, a_z) := f_{x, L_y, z}(a_x, a_z)`
for a receiver on the floor `y = room.Ly`. -/
noncomputable def floorKernel (room : CuboidRoom) (r : ℝ × ℝ) (a : ℝ × ℝ) : ℝ :=
  channelGainSq r.1 room.Ly r.2 a

theorem floorKernel_def (room : CuboidRoom) (r a : ℝ × ℝ) :
    floorKernel room r a = ((r.1 - a.1) ^ 2 + room.Ly ^ 2 + (r.2 - a.2) ^ 2)⁻¹ := by
  rw [floorKernel, channelGainSq_def]

@[simp]
theorem floorKernel_apply (room : CuboidRoom) (r a : ℝ × ℝ) :
    floorKernel room r a = channelGainSq r.1 room.Ly r.2 a := by
  rw [floorKernel]

theorem floorKernel_pos (room : CuboidRoom) (r a : ℝ × ℝ) : 0 < floorKernel room r a := by
  rw [floorKernel_apply]
  exact channelGainSq_pos room.hLy a

theorem floorKernel_le_inv_sq (room : CuboidRoom) (r a : ℝ × ℝ) :
    floorKernel room r a ≤ (room.Ly ^ 2)⁻¹ := by
  rw [floorKernel_apply]
  exact channelGainSq_le_inv_sq room.hLy a

theorem continuous_floorKernel (room : CuboidRoom) (r : ℝ × ℝ) :
    Continuous (floorKernel room r) := by
  have h : floorKernel room r = fun a ↦ channelGainSq r.1 room.Ly r.2 a :=
    funext (floorKernel_apply room r)
  rw [h]
  exact continuous_channelGainSq room.hLy

/-- Bundled continuous function `f_{xyz}` on the compact transmit aperture. -/
noncomputable def channelGainSqC {room : CuboidRoom} (tx : TransmitRectangle room)
    (x : ℝ) {y : ℝ} (z : ℝ) (hy : 0 < y) : C(tx.carrier, ℝ) :=
  ⟨fun a ↦ channelGainSq x y z a.1, (continuous_channelGainSq hy).comp continuous_subtype_val⟩

@[simp]
theorem channelGainSqC_apply {room : CuboidRoom} (tx : TransmitRectangle room)
    (x : ℝ) {y : ℝ} (z : ℝ) (hy : 0 < y) (a : tx.carrier) :
    channelGainSqC tx x z hy a = channelGainSq x y z a.1 := by
  rw [channelGainSqC]; rfl

/-- Bundled continuous floor kernel `f_{xz}` on the compact transmit aperture. -/
noncomputable def floorKernelC {room : CuboidRoom} (tx : TransmitRectangle room) (r : ℝ × ℝ) :
    C(tx.carrier, ℝ) :=
  channelGainSqC tx r.1 r.2 room.hLy

@[simp]
theorem floorKernelC_apply {room : CuboidRoom} (tx : TransmitRectangle room) (r : ℝ × ℝ)
    (a : tx.carrier) : floorKernelC tx r a = floorKernel room r a.1 := by
  rw [floorKernelC, channelGainSqC_apply, floorKernel_apply]

theorem analyticOnNhd_floorKernel (room : CuboidRoom) (r : ℝ × ℝ) :
    AnalyticOnNhd ℝ (floorKernel room r) univ := by
  intro a _
  have hden : (r.1 - a.1) ^ 2 + room.Ly ^ 2 + (r.2 - a.2) ^ 2 ≠ 0 := by
    have := room.hLy
    positivity
  have hfst : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ r.1 - p.1) a :=
    analyticAt_const.sub ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt a)
  have hsnd : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ r.2 - p.2) a :=
    analyticAt_const.sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt a)
  have hsum : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (r.1 - p.1) ^ 2 + room.Ly ^ 2 + (r.2 - p.2) ^ 2) a :=
    ((hfst.pow 2).add analyticAt_const).add (hsnd.pow 2)
  have hfn : floorKernel room r = fun p : ℝ × ℝ ↦
      ((r.1 - p.1) ^ 2 + room.Ly ^ 2 + (r.2 - p.2) ^ 2)⁻¹ :=
    funext (floorKernel_def room r)
  rw [hfn]
  exact hsum.inv hden

theorem floorKernel_le_channelGainSq (room : CuboidRoom) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ room.Ly)
    (r a : ℝ × ℝ) : floorKernel room r a ≤ channelGainSq r.1 y r.2 a := by
  rw [floorKernel_def, channelGainSq_def]
  have hden : 0 < (r.1 - a.1) ^ 2 + y ^ 2 + (r.2 - a.2) ^ 2 := by positivity
  have hysq : y ^ 2 ≤ room.Ly ^ 2 := by nlinarith
  exact (inv_le_inv₀ (by linarith) hden).mpr (by linarith)

theorem floorKernel_lt_channelGainSq (room : CuboidRoom) {y : ℝ} (hy0 : 0 < y) (hy : y < room.Ly)
    (r a : ℝ × ℝ) : floorKernel room r a < channelGainSq r.1 y r.2 a := by
  rw [floorKernel_def, channelGainSq_def]
  have hden : 0 < (r.1 - a.1) ^ 2 + y ^ 2 + (r.2 - a.2) ^ 2 := by positivity
  have hysq : y ^ 2 < room.Ly ^ 2 := by nlinarith
  exact (inv_lt_inv₀ (by linarith) hden).mpr (by linarith)

/-! ### Power Distributions and Expected Received Power Functional -/

/-- Space `Ω` of normalized transmit power distributions on a domain `K`, modeled as Borel
probability measures equipped with the topology of weak convergence. -/
abbrev PowerDist (K : Type*) [MeasurableSpace K] :=
  ProbabilityMeasure K

/-- Expected channel gain `Φ_P{f} = ∫ a, f a ∂P` induced by power distribution `P`. -/
noncomputable def rxPower {K : Type*} [MeasurableSpace K]
    (P : PowerDist K) (f : K → ℝ) : ℝ :=
  ∫ a, f a ∂(P : Measure K)

theorem rxPower_def {K : Type*} [MeasurableSpace K]
    (P : PowerDist K) (f : K → ℝ) :
    rxPower P f = ∫ a, f a ∂(P : Measure K) := by
  rw [rxPower]

theorem continuous_rxPower {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (f : C(K, ℝ)) :
    Continuous (fun P : PowerDist K ↦ rxPower P f) := by
  simp_rw [rxPower_def]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

theorem rxPower_floor_le_rxPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ room.Ly) :
    rxPower P (fun a ↦ floorKernel room r a.1) ≤
      rxPower P (fun a ↦ channelGainSq r.1 y r.2 a.1) := by
  rw [rxPower_def, rxPower_def]
  have hg : Continuous (channelGainSqC tx r.1 r.2 hy0) :=
    (channelGainSqC tx r.1 r.2 hy0).continuous
  have hg_fun : (fun a : tx.carrier ↦ channelGainSq r.1 y r.2 a.1) =
      ⇑(channelGainSqC tx r.1 r.2 hy0) := by
    ext a
    simp
  rw [hg_fun]
  refine integral_mono_of_nonneg ?_ (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  · exact Filter.Eventually.of_forall fun a ↦ (floorKernel_pos room r a.1).le
  · exact Filter.Eventually.of_forall fun a ↦ by
      simpa using floorKernel_le_channelGainSq room hy0 hy r a.1

theorem rxPower_floor_lt_rxPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) {y : ℝ} (hy0 : 0 < y) (hy : y < room.Ly) :
    rxPower P (fun a ↦ floorKernel room r a.1) <
      rxPower P (fun a ↦ channelGainSq r.1 y r.2 a.1) := by
  let g : tx.carrier → ℝ := fun a ↦ channelGainSq r.1 y r.2 a.1 - floorKernel room r a.1
  have hg_cont : Continuous g :=
    ((continuous_channelGainSq hy0).comp continuous_subtype_val).sub
      ((continuous_floorKernel room r).comp continuous_subtype_val)
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨(0, 0), tx.zero_mem_carrier⟩, mem_univ _⟩) hg_cont.continuousOn
  have hδ : 0 < g a₀ := sub_pos.mpr (floorKernel_lt_channelGainSq room hy0 hy r a₀.1)
  have hf_int : Integrable (fun a : tx.carrier ↦ floorKernel room r a.1) (P : Measure tx.carrier) :=
    ((floorKernelC tx r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (Filter.Eventually.of_forall fun a ↦ by simp)
  have hg_int : Integrable (fun a : tx.carrier ↦ channelGainSq r.1 y r.2 a.1)
      (P : Measure tx.carrier) :=
    ((channelGainSqC tx r.1 r.2 hy0).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (Filter.Eventually.of_forall fun a ↦ by simp)
  have hle : rxPower P (fun a ↦ floorKernel room r a.1) + g a₀ ≤
      rxPower P (fun a ↦ channelGainSq r.1 y r.2 a.1) := by
    have hc_int : ∫ _ : tx.carrier, g a₀ ∂(P : Measure tx.carrier) = g a₀ := by simp
    rw [rxPower_def, rxPower_def, ← hc_int]
    have hconst : Integrable (fun _ : tx.carrier ↦ g a₀) (P : Measure tx.carrier) :=
      integrable_const _
    rw [← integral_add hf_int hconst]
    refine integral_mono (hf_int.add hconst) hg_int fun a ↦ ?_
    have hle_a : g a₀ ≤ g a := ha₀ (mem_univ a)
    dsimp only [g] at hle_a
    linarith
  linarith

/-- Convex combination `(1 - t) P + t Q` of two probability distributions for `t ∈ [0, 1]`. -/
noncomputable def convexComb {K : Type*} [MeasurableSpace K]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P Q : ProbabilityMeasure K) :
    ProbabilityMeasure K :=
  ⟨ENNReal.ofReal (1 - t) • (P : Measure K) + ENNReal.ofReal t • (Q : Measure K), by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) ht0]
    norm_num⟩

@[simp]
theorem toMeasure_convexComb {K : Type*} [MeasurableSpace K]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P Q : ProbabilityMeasure K) :
    (convexComb t ht0 ht1 P Q : Measure K) =
      ENNReal.ofReal (1 - t) • (P : Measure K) + ENNReal.ofReal t • (Q : Measure K) := by
  rw [convexComb]; rfl

theorem rxPower_convexComb {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P Q : PowerDist K) (f : C(K, ℝ)) :
    rxPower (convexComb t ht0 ht1 P Q) f = (1 - t) * rxPower P f + t * rxPower Q f := by
  rw [rxPower_def, rxPower_def, rxPower_def, toMeasure_convexComb]
  have hfP : Integrable f (P : Measure K) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfQ : Integrable f (Q : Measure K) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable f (ENNReal.ofReal (1 - t) • (P : Measure K)) :=
    hfP.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal t • (Q : Measure K)) :=
    hfQ.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul]

/-- Dirac point-mass power distribution concentrated at a single antenna location `a ∈ K`. -/
noncomputable def diracDist {K : Type*} [MeasurableSpace K] (a : K) : ProbabilityMeasure K :=
  ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩

@[simp]
theorem toMeasure_diracDist {K : Type*} [MeasurableSpace K] (a : K) :
    (diracDist a : Measure K) = Measure.dirac a := by
  rw [diracDist]; rfl

@[simp]
theorem rxPower_diracDist {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (a : K) (f : C(K, ℝ)) :
    rxPower (diracDist a) f = f a := by
  rw [rxPower_def, toMeasure_diracDist]
  exact integral_dirac' (⇑f) a f.continuous.stronglyMeasurable

/-- Lemma 1 (repaired on Borel probability measures): the space `PowerDist tx.carrier` of transmit
power distributions is compact in the weak topology, closed under `convexComb`, and embeds onto a
convex set of expectation functionals on `C(tx.carrier, ℝ)`. -/
theorem omega_compact_and_convex {room : CuboidRoom} (tx : TransmitRectangle room) :
    CompactSpace (PowerDist tx.carrier) ∧
      (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P Q : PowerDist tx.carrier),
        (convexComb t ht0 ht1 P Q : Measure tx.carrier) =
          ENNReal.ofReal (1 - t) • (P : Measure tx.carrier) +
            ENNReal.ofReal t • (Q : Measure tx.carrier) ∧
        ∀ f : C(tx.carrier, ℝ),
          rxPower (convexComb t ht0 ht1 P Q) f =
            (1 - t) * rxPower P f + t * rxPower Q f) ∧
      Convex ℝ
        {φ : C(tx.carrier, ℝ) → ℝ |
          ∃ P : PowerDist tx.carrier, φ = fun (f : C(tx.carrier, ℝ)) ↦ rxPower P f} := by
  refine ⟨inferInstance, fun t ht0 ht1 P Q ↦
    ⟨toMeasure_convexComb t ht0 ht1 P Q, rxPower_convexComb t ht0 ht1 P Q⟩, ?_⟩
  rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩ a b ha hb hab
  refine ⟨convexComb b hb (by linarith) P Q, ?_⟩
  ext f
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    rxPower_convexComb, show a = 1 - b by linarith]

/-! ### Non-Vacuity Sample Environment (2m × 2m × 2m Room) -/

/-- Sample `2m × 2m × 2m` room matching the `1/1` height-to-width benchmark geometry. -/
def sampleRoom : CuboidRoom where
  Lx := 2
  Ly := 2
  Lz := 2
  hLx := by norm_num
  hLy := by norm_num
  hLz := by norm_num

@[simp] theorem sampleRoom_Lx : sampleRoom.Lx = 2 := by rw [sampleRoom]
@[simp] theorem sampleRoom_Ly : sampleRoom.Ly = 2 := by rw [sampleRoom]
@[simp] theorem sampleRoom_Lz : sampleRoom.Lz = 2 := by rw [sampleRoom]

/-- Full-ceiling `2m × 2m` transmit aperture for `sampleRoom`. -/
def sampleAperture : TransmitRectangle sampleRoom where
  Lax := 2
  Laz := 2
  hLax_pos := by norm_num
  hLax_le := by norm_num [sampleRoom]
  hLaz_pos := by norm_num
  hLaz_le := by norm_num [sampleRoom]

@[simp] theorem sampleAperture_Lax : sampleAperture.Lax = 2 := by rw [sampleAperture]
@[simp] theorem sampleAperture_Laz : sampleAperture.Laz = 2 := by rw [sampleAperture]

/-- One-dimensional central transmit line segment along the `z`-axis in `sampleAperture`. -/
def sampleLineSegment : LineSegmentAperture sampleAperture where
  base := (0, 0)
  dir := (0, 1)
  a := -1
  b := 1
  hdir := by simp
  hab := by norm_num
  hmem := fun t ht ↦ by
    simp only [TransmitRectangle.mem_carrier, sampleAperture]
    norm_num at ht ⊢
    exact ⟨ht.1, ht.2⟩

@[simp] theorem sampleLineSegment_base : sampleLineSegment.base = (0, 0) := by
  rw [sampleLineSegment]

@[simp] theorem sampleLineSegment_dir : sampleLineSegment.dir = (0, 1) := by
  rw [sampleLineSegment]

@[simp] theorem sampleLineSegment_a : sampleLineSegment.a = -1 := by rw [sampleLineSegment]
@[simp] theorem sampleLineSegment_b : sampleLineSegment.b = 1 := by rw [sampleLineSegment]

/-- Symmetric four-corner receiver lattice on the floor of `sampleRoom`. -/
noncomputable def sampleRxGrid : Finset (ℝ × ℝ) := by
  classical exact {(-1, -1), (-1, 1), (1, -1), (1, 1)}

theorem sampleRxGrid_def :
    sampleRxGrid = by classical exact {(-1, -1), (-1, 1), (1, -1), (1, 1)} := by
  rw [sampleRxGrid]

theorem mem_sampleRxGrid (r : ℝ × ℝ) :
    r ∈ sampleRxGrid ↔ r = (-1, -1) ∨ r = (-1, 1) ∨ r = (1, -1) ∨ r = (1, 1) := by
  classical
  rw [sampleRxGrid_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem sampleRxGrid_nonempty : sampleRxGrid.Nonempty := by
  classical
  refine ⟨(-1, -1), ?_⟩
  simp [sampleRxGrid]

theorem sampleRxGrid_subset_floorBox :
    ∀ r ∈ sampleRxGrid, r ∈ sampleRoom.floorBox := by
  classical
  intro r hr
  simp only [sampleRxGrid, Finset.mem_insert, Finset.mem_singleton] at hr
  simp only [CuboidRoom.mem_floorBox, sampleRoom]
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

end Papers.arxiv_2307_02076
