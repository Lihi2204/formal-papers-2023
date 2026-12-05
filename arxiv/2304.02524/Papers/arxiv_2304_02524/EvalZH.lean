module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.EvalZHPi

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Int.ExactDiv

/-!
# Section 3.2: Magic-State Folding, Lemma 7, Lemma 8, and Theorem 5 (`FP^#P`-Completeness)

Completes Section 3 of Laakkonen, Meichanetzidis, and van de Wetering
(`arXiv:2304.02524`): **Lemma 7** (`completeness_zh_magic_copy`), **Lemma 8**
(`zhStepDiagrams_spec`, `evalZHFrag_step_funcTuringReducible`), and **Theorem 5**
(`evalZHFrag_fpWithSharpPComplete`, plus Clifford+T witness `cliffordTDiagramWitness`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

private lemma map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-! ### Lemma 7 -/

/-- **Lemma 7 (, `qpl_paper.tex:493–506`)**: magic-state copy identity
folding two `1`-legged `a`-labeled H-boxes into one `a`-labeled H-box and one `a^2`-labeled H-box
via a `3`-legged X-spider and three `0`-labeled H-boxes. -/
theorem completeness_zh_magic_copy (a : ℂ) (x₁ x₂ : Bool) :
    hBoxTensor 1 a (fun _ ↦ x₁) * hBoxTensor 1 a (fun _ ↦ x₂) =
      ∑ u : Bool, ∑ z : Bool,
        xSpiderTensor 3 0 ![x₁, x₂, u] *
          (hBoxTensor 3 0 ![x₁, x₂, !z] * hBoxTensor 2 0 ![!x₁, z] *
            hBoxTensor 2 0 ![!x₂, z]) *
          hBoxTensor 1 a (fun _ ↦ u) * hBoxTensor 1 (a ^ 2) (fun _ ↦ z) :=
  hbox_copy_identity a x₁ x₂

/-! ### Lemma 8: `Eval-ZH_{π/2^{k+1}} → Eval-ZH_{π/2^k}` -/

private def magicCopyRawNodes (x₁ x₂ uOut z nx₁ nx₂ nz : ℕ) : List RawZHNode :=
  [((true, false), ([x₁, nx₁], (0, true))),
   ((true, false), ([x₂, nx₂], (0, true))),
   ((true, false), ([z, nz], (0, true))),
   ((true, false), ([x₁, x₂, uOut], (0, false))),
   ((true, true), ([x₁, x₂, nz], (0, false))),
   ((true, true), ([nx₁, z], (0, false))),
   ((true, true), ([nx₂, z], (0, false))),
   ((false, false), ([z], (1, false)))]

private def stepRawNodesZH (W idx : ℕ) (rn : RawZHNode) : List RawZHNode :=
  let base := W + 1 + 6 * idx
  let uIn := if idx = 0 then W else W + 1 + 6 * (idx - 1)
  let uOut := base
  let wOdd := base + 1
  let z := base + 2
  let nx₁ := base + 3
  let nx₂ := base + 4
  let nz := base + 5
  let pinIdle : List RawZHNode :=
    [((true, false), ([uIn, uOut], (0, false))),
     ((true, false), ([wOdd], (0, false))),
     ((true, false), ([z], (0, false))),
     ((true, false), ([nx₁], (0, false))),
     ((true, false), ([nx₂], (0, false))),
     ((true, false), ([nz], (0, false)))]
  if rn.1.1 then
    rn :: pinIdle
  else
    let n := rn.2.2.1
    let q := n.ediv 2
    if n.emod 2 == 0 then
      ((false, false), (rn.2.1, (q, false))) :: pinIdle
    else
      match rn.2.1 with
      | [] =>
        ((false, false), ([wOdd], (q, false))) ::
          magicCopyRawNodes uIn wOdd uOut z nx₁ nx₂ nz
      | w₀ :: rest =>
        ((false, false), (w₀ :: rest, (q, false))) ::
          ((true, false), ([wOdd], (0, false))) ::
          magicCopyRawNodes uIn w₀ uOut z nx₁ nx₂ nz

private def zhStepRaw (raw : ℕ × List RawZHNode) :
    (ℕ × List RawZHNode) × (ℕ × List RawZHNode) :=
  let W := raw.1
  let M := raw.2.length
  let W' := W + 1 + 6 * M
  let uFinal := if M = 0 then W else W + 1 + 6 * (M - 1)
  let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
  let baseNodes : List RawZHNode :=
    ((true, false), ([W], (0, false))) ::
      ((List.range M).flatMap fun idx ↦ stepRawNodesZH W idx (raw.2.getD idx dummyRN))
  ((W', baseNodes ++ [((true, false), ([uFinal], (0, false)))]),
   (W', baseNodes ++ [((true, false), ([uFinal], (0, true)))]))

/-- Step compiler rewriting any scalar diagram `D : ZHFragDiagram (k + 1)` into a pair of diagrams
`(D₁, D₂)` in `ZHFragDiagram k` by unfolding odd multiples `(2q + 1)π / 2^{k+1}`, folding all
`exp(iπ / 2^{k+1})`-labeled `1`-legged H-boxes via **Lemma 7**, and splitting the single remaining
magic box (**Lemma 8**). -/
def zhStepDiagrams (k : ℕ) (D : ZHFragDiagram (k + 1)) :
    ZHFragDiagram k × ZHFragDiagram k :=
  let p := zhStepRaw (rawOfZHFragDiagram (k + 1) D)
  (zhFragDiagramOfRaw k p.1, zhFragDiagramOfRaw k p.2)

private def castWire {W W' : ℕ} (h : W ≤ W') (i : Fin W) : Fin W' :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

private def stepFragNodesZH (k : ℕ) {W W' : ℕ} (idx : ℕ) (nd : ZHFragNode (k + 1) W)
    (hbound : W + 1 + 6 * (idx + 1) ≤ W') : List (ZHFragNode k W') :=
  let hW : W ≤ W' := by omega
  let base := W + 1 + 6 * idx
  let uIn : Fin W' := ⟨if idx = 0 then W else W + 1 + 6 * (idx - 1), by split_ifs <;> omega⟩
  let uOut : Fin W' := ⟨base, by omega⟩
  let wOdd : Fin W' := ⟨base + 1, by omega⟩
  let z : Fin W' := ⟨base + 2, by omega⟩
  let nx₁ : Fin W' := ⟨base + 3, by omega⟩
  let nx₂ : Fin W' := ⟨base + 4, by omega⟩
  let nz : Fin W' := ⟨base + 5, by omega⟩
  let pinIdle : List (ZHFragNode k W') :=
    [.xSpider [uIn, uOut] false, .xSpider [wOdd] false, .xSpider [z] false,
     .xSpider [nx₁] false, .xSpider [nx₂] false, .xSpider [nz] false]
  let copyFrag (x₂ : Fin W') : List (ZHFragNode k W') :=
    [.xSpider [uIn, nx₁] true, .xSpider [x₂, nx₂] true, .xSpider [z, nz] true,
     .xSpider [uIn, x₂, uOut] false, .hBox [uIn, x₂, nz] false,
     .hBox [nx₁, z] false, .hBox [nx₂, z] false, .zSpider [z] 1]
  match nd with
  | .xSpider legs isPi => .xSpider (legs.map (castWire hW)) isPi :: pinIdle
  | .hBox legs isNegOne => .hBox (legs.map (castWire hW)) isNegOne :: pinIdle
  | .zSpider legs n =>
    let q := n.ediv 2
    if n.emod 2 == 0 then
      .zSpider (legs.map (castWire hW)) q :: pinIdle
    else
      match legs with
      | [] => .zSpider [wOdd] q :: copyFrag wOdd
      | w₀ :: rest =>
        .zSpider ((w₀ :: rest).map (castWire hW)) q :: .xSpider [wOdd] false ::
          copyFrag (castWire hW w₀)

private lemma zhFragDiagramOfRaw_map_rawOfZHFragNode (k W' : ℕ) (ns : List (ZHFragNode k W')) :
    zhFragDiagramOfRaw k (W', ns.map rawOfZHFragNode) = ⟨W', ns⟩ := by
  simpa [rawOfZHFragDiagram_eq] using zhFragDiagramOfRaw_rawOfZHFragDiagram k ⟨W', ns⟩

private lemma stepRawNodesZH_eq_map (k : ℕ) {W W' : ℕ} (idx : ℕ) (nd : ZHFragNode (k + 1) W)
    (hbound : W + 1 + 6 * (idx + 1) ≤ W') :
    stepRawNodesZH W idx (rawOfZHFragNode nd) =
      (stepFragNodesZH k idx nd hbound).map rawOfZHFragNode := by
  have hmap_val : ∀ legs : List (Fin W),
      (legs.map (castWire (by omega : W ≤ W'))).map Fin.val = legs.map Fin.val := by
    intro legs; rw [List.map_map]; rfl
  cases nd with
  | xSpider legs isPi =>
    simp [stepRawNodesZH, stepFragNodesZH, hmap_val]
  | hBox legs isNegOne =>
    simp [stepRawNodesZH, stepFragNodesZH, hmap_val]
  | zSpider legs n =>
    by_cases hm : n.emod 2 = 0
    · simp [stepRawNodesZH, stepFragNodesZH, hm, hmap_val]
    · rcases legs with _ | ⟨w₀, rest⟩ <;>
        simp [stepRawNodesZH, stepFragNodesZH, hm, magicCopyRawNodes, castWire, List.map_map]

private def curOfTuple (b1 b0 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5

private def finSixReorderEquiv :
    (Fin 6 → Bool) ≃ Bool × (Bool × (Bool × (Bool × (Bool × Bool)))) where
  toFun cur := (cur 1, (cur 0, (cur 2, (cur 3, (cur 4, cur 5)))))
  invFun t := curOfTuple t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
  left_inv cur := by
    ext ⟨r, hr⟩
    interval_cases r <;> rfl
  right_inv := by
    rintro ⟨b1, b0, b2, b3, b4, b5⟩
    rfl

private def fragLegs {k W : ℕ} : ZHFragNode k W → List (Fin W)
  | .zSpider l _ => l
  | .xSpider l _ => l
  | .hBox l _ => l

private lemma apply_dep_fin {T : ∀ n : ℕ, (Fin n → Bool) → ℂ} {n m : ℕ} (h : n = m)
    (x : Fin n → Bool) (y : Fin m → Bool)
    (hxy : ∀ i : Fin n, x i = y ⟨i.1, h ▸ i.2⟩) :
    T n x = T m y := by
  subst h
  congr 1
  ext i
  exact hxy i

private lemma stepFragNodesZH_eval_congr (k : ℕ) {W W' : ℕ} (idx : ℕ) (nd : ZHFragNode (k + 1) W)
    (hbound : W + 1 + 6 * (idx + 1) ≤ W') {σ₁ σ₂ : Fin W' → Bool}
    (hlow : ∀ w : Fin W', w.1 < W + 1 + 6 * (idx + 1) → σ₁ w = σ₂ w) :
    ((stepFragNodesZH k idx nd hbound).map fun fn ↦ fn.toZHNode.eval σ₁).prod =
      ((stepFragNodesZH k idx nd hbound).map fun fn ↦ fn.toZHNode.eval σ₂).prod := by
  have hfn_eq : ∀ fn ∈ stepFragNodesZH k idx nd hbound,
      ∀ w ∈ fragLegs fn, w.1 < W + 1 + 6 * (idx + 1) := by
    have hcast : ∀ (legs : List (Fin W)) (w : Fin W'),
        w ∈ legs.map (castWire (by omega : W ≤ W')) → w.1 < W + 1 + 6 * (idx + 1) := by
      intro legs w hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      dsimp [castWire]; omega
    have hpair : ∀ {a b : Fin W'}, a.1 < W + 1 + 6 * (idx + 1) → b.1 < W + 1 + 6 * (idx + 1) →
        ∀ w ∈ ([a, b] : List (Fin W')), w.1 < W + 1 + 6 * (idx + 1) := by
      intro a b ha hb w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    have htriple : ∀ {a b c : Fin W'}, a.1 < W + 1 + 6 * (idx + 1) →
        b.1 < W + 1 + 6 * (idx + 1) → c.1 < W + 1 + 6 * (idx + 1) →
        ∀ w ∈ ([a, b, c] : List (Fin W')), w.1 < W + 1 + 6 * (idx + 1) := by
      intro a b c ha hb hc w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hsingle : ∀ {a : Fin W'}, a.1 < W + 1 + 6 * (idx + 1) →
        ∀ w ∈ ([a] : List (Fin W')), w.1 < W + 1 + 6 * (idx + 1) := by
      intro a ha w hw; rw [List.mem_singleton.mp hw]; exact ha
    have huIn_lt : (if idx = 0 then W else W + 1 + 6 * (idx - 1)) < W + 1 + 6 * (idx + 1) := by
      split_ifs <;> omega
    intro fn hfn
    unfold stepFragNodesZH at hfn
    cases nd with
    | xSpider legs isPi =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
      rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcast legs
      · exact hpair huIn_lt (by dsimp; omega)
      all_goals exact hsingle (by dsimp; omega)
    | hBox legs isNegOne =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
      rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcast legs
      · exact hpair huIn_lt (by dsimp; omega)
      all_goals exact hsingle (by dsimp; omega)
    | zSpider legs n =>
      dsimp only at hfn
      by_cases hm : (n.emod 2 == 0) = true
      · rw [ite_eq_left hm] at hfn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
        rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcast legs
        · exact hpair huIn_lt (by dsimp; omega)
        all_goals exact hsingle (by dsimp; omega)
      · rw [ite_eq_right hm] at hfn
        rcases legs with _ | ⟨w₀, rest⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
          rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsingle (by dsimp; omega)
          · exact hpair huIn_lt (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact htriple huIn_lt (by dsimp; omega) (by dsimp; omega)
          · exact htriple huIn_lt (by dsimp; omega) (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact hsingle (by dsimp; omega)
        · have hw0_lt : (castWire (by omega : W ≤ W') w₀).1 < W + 1 + 6 * (idx + 1) := by
            dsimp [castWire]; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
          rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcast (w₀ :: rest)
          · exact hsingle (by dsimp; omega)
          · exact hpair huIn_lt (by dsimp; omega)
          · exact hpair hw0_lt (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact htriple huIn_lt hw0_lt (by dsimp; omega)
          · exact htriple huIn_lt hw0_lt (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact hpair (by dsimp; omega) (by dsimp; omega)
          · exact hsingle (by dsimp; omega)
  congr 1
  refine List.map_congr_left fun fn hfn ↦ ?_
  have hlegs := hfn_eq fn hfn
  cases fn with
  | zSpider l m =>
    simp only [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk]
    congr 1; ext i; exact hlow l[i.1] (hlegs _ (List.getElem_mem i.2))
  | xSpider l p =>
    simp only [ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk]
    congr 1; ext i; exact hlow l[i.1] (hlegs _ (List.getElem_mem i.2))
  | hBox l b =>
    simp only [ZHFragNode.toZHNode_hBox, ZHNode.eval_mk]
    congr 1; ext i; exact hlow l[i.1] (hlegs _ (List.getElem_mem i.2))

private lemma magic_copy_sum_eq (k : ℕ) (x₁ x₂ : Bool) :
    let a : ℂ := Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ))
    (∑ uOut : Bool, ∑ z : Bool, ∑ nx₁ : Bool, ∑ nx₂ : Bool, ∑ nz : Bool,
      (xSpiderTensor 2 Real.pi ![x₁, nx₁] *
        (xSpiderTensor 2 Real.pi ![x₂, nx₂] *
          (xSpiderTensor 2 Real.pi ![z, nz] *
            (xSpiderTensor 3 0 ![x₁, x₂, uOut] *
              (hBoxTensor 3 0 ![x₁, x₂, nz] *
                (hBoxTensor 2 0 ![nx₁, z] *
                  (hBoxTensor 2 0 ![nx₂, z] *
                    zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![z]))))))) *
        hBoxTensor 1 a (fun _ ↦ uOut)) =
    hBoxTensor 1 a (fun _ ↦ x₁) * hBoxTensor 1 a (fun _ ↦ x₂) := by
  intro a
  have ha_sq : ∀ b : Bool,
      zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b] =
        hBoxTensor 1 (a ^ 2) (fun _ ↦ b) := by
    intro b
    rw [zSpiderTensor_one, hBoxTensor_one]
    cases b
    · simp
    · simp only [Matrix.cons_val_zero, ↓reduceIte]
      dsimp only [a]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast [pow_succ]; field_simp
  rw [hbox_copy_identity a x₁ x₂]
  refine Finset.sum_congr rfl fun uOut _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [ha_sq]
  cases x₁ <;> cases x₂ <;> cases uOut <;> cases z <;> simp

private lemma pin_idle_sum_eq (a : ℂ) (uVal : Bool) (valK : ℂ) :
    (∑ cur : Fin 6 → Bool,
      (valK * (xSpiderTensor 2 0 ![uVal, cur 0] *
        (xSpiderTensor 1 0 ![cur 1] * (xSpiderTensor 1 0 ![cur 2] *
          (xSpiderTensor 1 0 ![cur 3] * (xSpiderTensor 1 0 ![cur 4] *
            xSpiderTensor 1 0 ![cur 5])))))) * hBoxTensor 1 a (fun _ ↦ cur 0)) =
    valK * hBoxTensor 1 a (fun _ ↦ uVal) := by
  let cur₀ : Fin 6 → Bool := fun r ↦ if r.1 = 0 then uVal else false
  rw [Finset.sum_eq_single cur₀]
  · simp [cur₀]
  · intro cur _ hne
    have hex : ∃ r : Fin 6, cur r ≠ cur₀ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨⟨r, hr⟩, hr_ne⟩ := hex
    interval_cases r
    · have h0 : uVal ≠ cur 0 := fun h ↦ hr_ne (by simp [cur₀, h])
      simp [xSpiderTensor_two_zero, h0]
    · have h1 : cur 1 = true := by cases h : cur 1 <;> simp [cur₀, h] at hr_ne ⊢
      simp [h1]
    · have h2 : cur 2 = true := by cases h : cur 2 <;> simp [cur₀, h] at hr_ne ⊢
      simp [h2]
    · have h3 : cur 3 = true := by cases h : cur 3 <;> simp [cur₀, h] at hr_ne ⊢
      simp [h3]
    · have h4 : cur 4 = true := by cases h : cur 4 <;> simp [cur₀, h] at hr_ne ⊢
      simp [h4]
    · have h5 : cur 5 = true := by cases h : cur 5 <;> simp [cur₀, h] at hr_ne ⊢
      simp [h5]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma stepFragNodesZH_sum_slice_zSpider_odd (k : ℕ) {W W' : ℕ} (idx : ℕ)
    (legs : List (Fin W)) (n : ℤ) (hm : ¬ n.emod 2 = 0)
    (hbound : W + 1 + 6 * (idx + 1) ≤ W') (σBase : Fin W' → Bool) :
    let a : ℂ := Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ))
    let base := W + 1 + 6 * idx
    let uIn : Fin W' := ⟨if idx = 0 then W else W + 1 + 6 * (idx - 1), by split_ifs <;> omega⟩
    let upd (cur : Fin 6 → Bool) (w : Fin W') : Bool :=
      if hw : base ≤ w.1 ∧ w.1 < base + 6 then cur ⟨w.1 - base, by omega⟩ else σBase w
    (∑ cur : Fin 6 → Bool,
      ((stepFragNodesZH k idx (.zSpider legs n) hbound).map
        fun fn ↦ fn.toZHNode.eval (upd cur)).prod * hBoxTensor 1 a (fun _ ↦ cur 0)) =
    (ZHFragNode.zSpider (k := k + 1) legs n).toZHNode.eval (fun i ↦ σBase ⟨i.1, by omega⟩) *
      hBoxTensor 1 a (fun _ ↦ σBase uIn) := by
  intro a base uIn upd
  have hupd_lt : ∀ (cur : Fin 6 → Bool) (w : Fin W'), w.1 < base → upd cur w = σBase w := by
    intro cur w hw; dsimp only [upd]; rw [dite_eq_right (by omega)]
  have huIn_lt : uIn.1 < base := by dsimp only [uIn, base]; split_ifs <;> omega
  have hupd_uIn : ∀ cur, upd cur uIn = σBase uIn := fun cur ↦ hupd_lt cur uIn huIn_lt
  have hupd_cast : ∀ (cur : Fin 6 → Bool) (i : Fin W),
      upd cur (castWire (by omega : W ≤ W') i) = σBase ⟨i.1, by omega⟩ :=
    fun cur i ↦ hupd_lt cur _ (by dsimp only [castWire]; omega)
  have hupd_slice : ∀ (cur : Fin 6 → Bool) (r : Fin 6),
      upd cur ⟨base + r.1, by omega⟩ = cur r := by
    intro cur r; dsimp only [upd]; rw [dite_eq_left (by omega)]; congr 1; ext; dsimp only; omega
  set σW : Fin W → Bool := fun i ↦ σBase ⟨i.1, by omega⟩
  have hcopy_eval : ∀ (cur : Fin 6 → Bool) (x₂ : Fin W'),
      ([ZHFragNode.xSpider (k := k) (numWires := W') [uIn, ⟨base + 3, by omega⟩] true,
        .xSpider [x₂, ⟨base + 4, by omega⟩] true,
        .xSpider [⟨base + 2, by omega⟩, ⟨base + 5, by omega⟩] true,
        .xSpider [uIn, x₂, ⟨base, by omega⟩] false,
        .hBox [uIn, x₂, ⟨base + 5, by omega⟩] false,
        .hBox [⟨base + 3, by omega⟩, ⟨base + 2, by omega⟩] false,
        .hBox [⟨base + 4, by omega⟩, ⟨base + 2, by omega⟩] false,
        .zSpider [⟨base + 2, by omega⟩] 1].map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
      xSpiderTensor 2 Real.pi ![σBase uIn, cur 3] *
        (xSpiderTensor 2 Real.pi ![upd cur x₂, cur 4] *
          (xSpiderTensor 2 Real.pi ![cur 2, cur 5] *
            (xSpiderTensor 3 0 ![σBase uIn, upd cur x₂, cur 0] *
              (hBoxTensor 3 0 ![σBase uIn, upd cur x₂, cur 5] *
                (hBoxTensor 2 0 ![cur 3, cur 2] *
                  (hBoxTensor 2 0 ![cur 4, cur 2] *
                    zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 2])))))) := by
    intro cur x₂
    have h0 : upd cur ⟨base, by omega⟩ = cur 0 := by simpa using hupd_slice cur 0
    have h2 : upd cur ⟨base + 2, by omega⟩ = cur 2 := hupd_slice cur 2
    have h3 : upd cur ⟨base + 3, by omega⟩ = cur 3 := hupd_slice cur 3
    have h4 : upd cur ⟨base + 4, by omega⟩ = cur 4 := hupd_slice cur 4
    have h5 : upd cur ⟨base + 5, by omega⟩ = cur 5 := hupd_slice cur 5
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ZHFragNode.toZHNode_xSpider, ZHFragNode.toZHNode_hBox, ZHFragNode.toZHNode_zSpider,
      ZHNode.eval_mk, List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true,
      ZHGenKind.eval_xSpider, ZHGenKind.eval_hBox, ZHGenKind.eval_zSpider, Int.cast_one]
    congr 1
    · congr 1; ext i; fin_cases i <;> simp [hupd_uIn, h3]
    · congr 1
      · congr 1; ext i; fin_cases i <;> simp [h4]
      · congr 1
        · congr 1; ext i; fin_cases i <;> simp [h2, h5]
        · congr 1
          · congr 1; ext i; fin_cases i <;> simp [hupd_uIn, h0]
          · congr 1
            · congr 1; ext i; fin_cases i <;> simp [hupd_uIn, h5]
            · congr 1
              · congr 1; ext i; fin_cases i <;> simp [h3, h2]
              · congr 1
                · congr 1; ext i; fin_cases i <;> simp [h4, h2]
                · congr 1; ext i; fin_cases i; simp [h2]
  set q := n.ediv 2
  have hm1 : n.emod 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · exact (hm h0).elim
    · exact h1
  have hexp_odd :
      Complex.exp (Complex.I * (((n : ℝ) * Real.pi / (2 ^ (k + 1) : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((q : ℝ) * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ)) * a := by
    have hn : n = 2 * q + 1 := by
      have h1 := Int.mul_ediv_add_emod n 2
      change n = 2 * (n / 2) + 1; change n % 2 = 1 at hm1; omega
    have hnC : (n : ℂ) = 2 * (q : ℂ) + 1 := by exact_mod_cast hn
    dsimp only [a]
    push_cast [pow_succ]
    rw [← Complex.exp_add]
    congr 1; rw [hnC]; field_simp
  have hm_beq : (n.emod 2 == 0) = false := by simp [hm]
  rcases legs with _ | ⟨w₀, rest⟩
  · have hw1 : ∀ cur, upd cur ⟨base + 1, by omega⟩ = cur 1 := fun cur ↦ hupd_slice cur 1
    have hhead : ∀ cur,
        (ZHFragNode.zSpider (k := k) (numWires := W') [⟨base + 1, by omega⟩] q).toZHNode.eval
          (upd cur) =
        zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 1] := by
      intro cur
      rw [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, ZHGenKind.eval_zSpider]
      congr 1; ext i; fin_cases i; simp [hw1]
    have hc0 : ∀ cur,
        ([ZHFragNode.xSpider (k := k) (numWires := W') [uIn, ⟨base + 3, by omega⟩] true,
          .xSpider [⟨base + 1, by omega⟩, ⟨base + 4, by omega⟩] true,
          .xSpider [⟨base + 2, by omega⟩, ⟨base + 5, by omega⟩] true,
          .xSpider [uIn, ⟨base + 1, by omega⟩, ⟨base, by omega⟩] false,
          .hBox [uIn, ⟨base + 1, by omega⟩, ⟨base + 5, by omega⟩] false,
          .hBox [⟨base + 3, by omega⟩, ⟨base + 2, by omega⟩] false,
          .hBox [⟨base + 4, by omega⟩, ⟨base + 2, by omega⟩] false,
          .zSpider [⟨base + 2, by omega⟩] 1].map
            fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        xSpiderTensor 2 Real.pi ![σBase uIn, cur 3] *
          (xSpiderTensor 2 Real.pi ![cur 1, cur 4] *
            (xSpiderTensor 2 Real.pi ![cur 2, cur 5] *
              (xSpiderTensor 3 0 ![σBase uIn, cur 1, cur 0] *
                (hBoxTensor 3 0 ![σBase uIn, cur 1, cur 5] *
                  (hBoxTensor 2 0 ![cur 3, cur 2] *
                    (hBoxTensor 2 0 ![cur 4, cur 2] *
                      zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 2])))))) :=
      fun cur ↦ by rw [hcopy_eval cur ⟨base + 1, by omega⟩, hw1]
    have hprod : ∀ cur,
        ((stepFragNodesZH k idx (.zSpider [] n) hbound).map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 1] *
          (xSpiderTensor 2 Real.pi ![σBase uIn, cur 3] *
            (xSpiderTensor 2 Real.pi ![cur 1, cur 4] *
              (xSpiderTensor 2 Real.pi ![cur 2, cur 5] *
                (xSpiderTensor 3 0 ![σBase uIn, cur 1, cur 0] *
                  (hBoxTensor 3 0 ![σBase uIn, cur 1, cur 5] *
                    (hBoxTensor 2 0 ![cur 3, cur 2] *
                      (hBoxTensor 2 0 ![cur 4, cur 2] *
                        zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 2]))))))) :=
      fun cur ↦ by
        dsimp only [stepFragNodesZH]
        simp only [hm_beq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
        exact congrArg₂ (· * ·) (hhead cur) (hc0 cur)
    simp_rw [hprod]
    rw [← Equiv.sum_comp finSixReorderEquiv.symm]
    simp only [Fintype.sum_prod_type]
    have hcur_simp : ∀ b1 b0 b2 b3 b4 b5,
        finSixReorderEquiv.symm (b1, (b0, (b2, (b3, (b4, b5))))) =
          curOfTuple b1 b0 b2 b3 b4 b5 := fun _ _ _ _ _ _ ↦ rfl
    simp_rw [hcur_simp]
    have htuple : ∀ b1 : Bool,
        (∑ x : Bool, ∑ x_1 : Bool, ∑ x_2 : Bool, ∑ x_3 : Bool, ∑ x_4 : Bool,
          (zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b1] *
            (xSpiderTensor 2 Real.pi ![σBase uIn, x_2] *
              (xSpiderTensor 2 Real.pi ![b1, x_3] *
                (xSpiderTensor 2 Real.pi ![x_1, x_4] *
                  (xSpiderTensor 3 0 ![σBase uIn, b1, x] *
                    (hBoxTensor 3 0 ![σBase uIn, b1, x_4] *
                      (hBoxTensor 2 0 ![x_2, x_1] *
                        (hBoxTensor 2 0 ![x_3, x_1] *
                          zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![x_1])))))))) *
            hBoxTensor 1 a (fun _ ↦ x)) =
        zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b1] *
          (hBoxTensor 1 a (fun _ ↦ σBase uIn) * hBoxTensor 1 a (fun _ ↦ b1)) := by
      intro b1
      simp_rw [mul_assoc (zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b1]),
        ← Finset.mul_sum]
      exact congrArg (zSpiderTensor 1 ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b1] * ·)
        (magic_copy_sum_eq k (σBase uIn) b1)
    change (∑ b1 : Bool, ∑ b0 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool, _) = _
    simp only [curOfTuple]
    simp_rw [htuple]
    rw [Fintype.sum_bool, ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, ZHGenKind.eval_zSpider]
    dsimp only [List.length_nil]
    rw [zSpiderTensor_zero, hexp_odd]
    simp only [zSpiderTensor_one, Matrix.cons_val_zero, ↓reduceIte,
      Bool.false_eq_true, hBoxTensor_one]
    ring
  · have hw1 : ∀ cur, upd cur ⟨base + 1, by omega⟩ = cur 1 := fun cur ↦ hupd_slice cur 1
    have hw0 : ∀ cur, upd cur (castWire (by omega) w₀) = σW w₀ := fun cur ↦ hupd_cast cur w₀
    have hhead : ∀ cur,
        (ZHFragNode.zSpider (k := k) ((w₀ :: rest).map (castWire (by omega))) q).toZHNode.eval
          (upd cur) =
        zSpiderTensor (w₀ :: rest).length ((q : ℝ) * Real.pi / (2 ^ k : ℝ))
          (fun i ↦ σW (w₀ :: rest)[i.1]) := fun cur ↦ by
      rw [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, ZHGenKind.eval_zSpider]
      refine apply_dep_fin
        (T := fun m v ↦ zSpiderTensor m ((q : ℝ) * Real.pi / (2 ^ k : ℝ)) v)
        (List.length_map _) _ _ fun ⟨i, hi⟩ ↦ ?_
      rcases i with _ | i' <;> simp [hupd_cast, σW]
    have hx1 : ∀ cur,
        (ZHFragNode.xSpider (k := k) (numWires := W') [⟨base + 1, by omega⟩]
          false).toZHNode.eval (upd cur) =
        xSpiderTensor 1 0 ![cur 1] := by
      intro cur
      rw [ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk, ZHGenKind.eval_xSpider]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; ext i; fin_cases i; simp [hw1]
    have hc1 : ∀ cur,
        ([ZHFragNode.xSpider (k := k) (numWires := W') [uIn, ⟨base + 3, by omega⟩] true,
          .xSpider [castWire (by omega) w₀, ⟨base + 4, by omega⟩] true,
          .xSpider [⟨base + 2, by omega⟩, ⟨base + 5, by omega⟩] true,
          .xSpider [uIn, castWire (by omega) w₀, ⟨base, by omega⟩] false,
          .hBox [uIn, castWire (by omega) w₀, ⟨base + 5, by omega⟩] false,
          .hBox [⟨base + 3, by omega⟩, ⟨base + 2, by omega⟩] false,
          .hBox [⟨base + 4, by omega⟩, ⟨base + 2, by omega⟩] false,
          .zSpider [⟨base + 2, by omega⟩] 1].map
            fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        xSpiderTensor 2 Real.pi ![σBase uIn, cur 3] *
          (xSpiderTensor 2 Real.pi ![σW w₀, cur 4] *
            (xSpiderTensor 2 Real.pi ![cur 2, cur 5] *
              (xSpiderTensor 3 0 ![σBase uIn, σW w₀, cur 0] *
                (hBoxTensor 3 0 ![σBase uIn, σW w₀, cur 5] *
                  (hBoxTensor 2 0 ![cur 3, cur 2] *
                    (hBoxTensor 2 0 ![cur 4, cur 2] *
                      zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 2])))))) :=
      fun cur ↦ by rw [hcopy_eval cur (castWire (by omega) w₀), hw0]
    have hprod : ∀ cur,
        ((stepFragNodesZH k idx (.zSpider (w₀ :: rest) n) hbound).map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        zSpiderTensor (w₀ :: rest).length ((q : ℝ) * Real.pi / (2 ^ k : ℝ))
          (fun i ↦ σW (w₀ :: rest)[i.1]) *
          (xSpiderTensor 1 0 ![cur 1] *
            (xSpiderTensor 2 Real.pi ![σBase uIn, cur 3] *
              (xSpiderTensor 2 Real.pi ![σW w₀, cur 4] *
                (xSpiderTensor 2 Real.pi ![cur 2, cur 5] *
                  (xSpiderTensor 3 0 ![σBase uIn, σW w₀, cur 0] *
                    (hBoxTensor 3 0 ![σBase uIn, σW w₀, cur 5] *
                      (hBoxTensor 2 0 ![cur 3, cur 2] *
                        (hBoxTensor 2 0 ![cur 4, cur 2] *
                          zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![cur 2])))))))) :=
      fun cur ↦ by
        dsimp only [stepFragNodesZH]
        simp only [hm_beq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
        exact congrArg₂ (· * ·) (hhead cur) (congrArg₂ (· * ·) (hx1 cur) (hc1 cur))
    simp_rw [hprod]
    rw [← Equiv.sum_comp finSixReorderEquiv.symm]
    simp only [Fintype.sum_prod_type]
    have hcur_simp : ∀ b1 b0 b2 b3 b4 b5,
        finSixReorderEquiv.symm (b1, (b0, (b2, (b3, (b4, b5))))) =
          curOfTuple b1 b0 b2 b3 b4 b5 := fun _ _ _ _ _ _ ↦ rfl
    simp_rw [hcur_simp]
    change (∑ b1 : Bool, ∑ b0 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool, _) = _
    simp only [curOfTuple]
    set zVal := zSpiderTensor (w₀ :: rest).length ((q : ℝ) * Real.pi / (2 ^ k : ℝ))
      (fun i ↦ σW (w₀ :: rest)[i.1])
    have hinner : ∀ b1 : Bool,
        (∑ b0 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool,
          (zVal * (xSpiderTensor 1 0 ![b1] *
            (xSpiderTensor 2 Real.pi ![σBase uIn, b3] *
              (xSpiderTensor 2 Real.pi ![σW w₀, b4] *
                (xSpiderTensor 2 Real.pi ![b2, b5] *
                  (xSpiderTensor 3 0 ![σBase uIn, σW w₀, b0] *
                    (hBoxTensor 3 0 ![σBase uIn, σW w₀, b5] *
                      (hBoxTensor 2 0 ![b3, b2] *
                        (hBoxTensor 2 0 ![b4, b2] *
                          zSpiderTensor 1 ((1 : ℝ) * Real.pi / (2 ^ k : ℝ)) ![b2]))))))))) *
            hBoxTensor 1 a (fun _ ↦ b0)) =
        (zVal * xSpiderTensor 1 0 ![b1]) *
          (hBoxTensor 1 a (fun _ ↦ σBase uIn) * hBoxTensor 1 a (fun _ ↦ σW w₀)) := by
      intro b1
      simp_rw [← mul_assoc zVal (xSpiderTensor 1 0 ![b1]),
        mul_assoc (zVal * xSpiderTensor 1 0 ![b1]), ← Finset.mul_sum]
      exact congrArg (zVal * xSpiderTensor 1 0 ![b1] * ·)
        (magic_copy_sum_eq k (σBase uIn) (σW w₀))
    simp_rw [hinner]
    rw [Fintype.sum_bool]
    simp only [xSpiderTensor_one_zero, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true,
      mul_zero, zero_mul, zero_add, mul_one]
    have hz_absorb : zVal * hBoxTensor 1 a (fun _ ↦ σW w₀) =
        (ZHFragNode.zSpider (k := k + 1) (w₀ :: rest) n).toZHNode.eval σW := by
      dsimp only [zVal]
      rw [ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk, ZHGenKind.eval_zSpider,
        zSpiderTensor_eq_ite, zSpiderTensor_eq_ite, hexp_odd, hBoxTensor_one]
      simp only [Fin.getElem_fin]
      by_cases hf : ∀ j : Fin (w₀ :: rest).length, σW (w₀ :: rest)[j.1] = false
      · have hw0_f : σW w₀ = false := hf ⟨0, by simp⟩
        have hnt : ¬ ∀ j : Fin (w₀ :: rest).length, σW (w₀ :: rest)[j.1] = true := fun ht ↦ by
          have := ht ⟨0, by simp⟩; simp [hw0_f] at this
        simp only [ite_eq_left hf, ite_eq_right hnt, hw0_f, Bool.false_eq_true, ↓reduceIte,
          add_zero, mul_one]
      · by_cases ht : ∀ j : Fin (w₀ :: rest).length, σW (w₀ :: rest)[j.1] = true
        · have hw0_t : σW w₀ = true := ht ⟨0, by simp⟩
          simp only [ite_eq_right hf, ite_eq_left ht, hw0_t, ↓reduceIte, zero_add]
        · simp only [ite_eq_right hf, ite_eq_right ht, zero_add, zero_mul]
    rw [← mul_assoc, mul_right_comm zVal, hz_absorb]

private lemma stepFragNodesZH_sum_slice (k : ℕ) {W W' : ℕ} (idx : ℕ) (nd : ZHFragNode (k + 1) W)
    (hbound : W + 1 + 6 * (idx + 1) ≤ W') (σBase : Fin W' → Bool) :
    let a : ℂ := Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ))
    let base := W + 1 + 6 * idx
    let uIn : Fin W' := ⟨if idx = 0 then W else W + 1 + 6 * (idx - 1), by split_ifs <;> omega⟩
    let upd (cur : Fin 6 → Bool) (w : Fin W') : Bool :=
      if hw : base ≤ w.1 ∧ w.1 < base + 6 then cur ⟨w.1 - base, by omega⟩ else σBase w
    (∑ cur : Fin 6 → Bool,
      ((stepFragNodesZH k idx nd hbound).map fun fn ↦ fn.toZHNode.eval (upd cur)).prod *
        hBoxTensor 1 a (fun _ ↦ cur 0)) =
    nd.toZHNode.eval (fun i ↦ σBase ⟨i.1, by omega⟩) * hBoxTensor 1 a (fun _ ↦ σBase uIn) := by
  intro a base uIn upd
  have hupd_lt : ∀ (cur : Fin 6 → Bool) (w : Fin W'), w.1 < base → upd cur w = σBase w := by
    intro cur w hw; dsimp only [upd]; rw [dite_eq_right (by omega)]
  have huIn_lt : uIn.1 < base := by dsimp only [uIn, base]; split_ifs <;> omega
  have hupd_uIn : ∀ cur, upd cur uIn = σBase uIn := fun cur ↦ hupd_lt cur uIn huIn_lt
  have hupd_cast : ∀ (cur : Fin 6 → Bool) (i : Fin W),
      upd cur (castWire (by omega : W ≤ W') i) = σBase ⟨i.1, by omega⟩ :=
    fun cur i ↦ hupd_lt cur _ (by dsimp only [castWire]; omega)
  have hupd_slice : ∀ (cur : Fin 6 → Bool) (r : Fin 6),
      upd cur ⟨base + r.1, by omega⟩ = cur r := by
    intro cur r; dsimp only [upd]; rw [dite_eq_left (by omega)]; congr 1; ext; dsimp only; omega
  set σW : Fin W → Bool := fun i ↦ σBase ⟨i.1, by omega⟩
  have hpin_eval : ∀ (cur : Fin 6 → Bool),
      ([ZHFragNode.xSpider (k := k) (numWires := W') [uIn, ⟨base, by omega⟩] false,
        .xSpider [⟨base + 1, by omega⟩] false, .xSpider [⟨base + 2, by omega⟩] false,
        .xSpider [⟨base + 3, by omega⟩] false, .xSpider [⟨base + 4, by omega⟩] false,
        .xSpider [⟨base + 5, by omega⟩] false].map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
      xSpiderTensor 2 0 ![σBase uIn, cur 0] *
        (xSpiderTensor 1 0 ![cur 1] * (xSpiderTensor 1 0 ![cur 2] *
          (xSpiderTensor 1 0 ![cur 3] * (xSpiderTensor 1 0 ![cur 4] *
            xSpiderTensor 1 0 ![cur 5])))) := by
    intro cur
    have h0 : upd cur ⟨base, by omega⟩ = cur 0 := by simpa using hupd_slice cur 0
    have h1 : upd cur ⟨base + 1, by omega⟩ = cur 1 := hupd_slice cur 1
    have h2 : upd cur ⟨base + 2, by omega⟩ = cur 2 := hupd_slice cur 2
    have h3 : upd cur ⟨base + 3, by omega⟩ = cur 3 := hupd_slice cur 3
    have h4 : upd cur ⟨base + 4, by omega⟩ = cur 4 := hupd_slice cur 4
    have h5 : upd cur ⟨base + 5, by omega⟩ = cur 5 := hupd_slice cur 5
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk, List.length_cons, List.length_nil,
      Bool.false_eq_true, ↓reduceIte, ZHGenKind.eval_xSpider]
    congr 1
    · congr 1; ext i; fin_cases i <;> simp [hupd_uIn, h0]
    · congr 1
      · congr 1; ext i; fin_cases i; simp [h1]
      · congr 1
        · congr 1; ext i; fin_cases i; simp [h2]
        · congr 1
          · congr 1; ext i; fin_cases i; simp [h3]
          · congr 1
            · congr 1; ext i; fin_cases i; simp [h4]
            · congr 1; ext i; fin_cases i; simp [h5]
  cases nd with
  | xSpider legs isPi =>
    have hhead : ∀ cur,
        (ZHFragNode.xSpider (k := k) (legs.map (castWire (by omega))) isPi).toZHNode.eval
          (upd cur) =
        (ZHFragNode.xSpider (k := k + 1) legs isPi).toZHNode.eval σW := fun cur ↦ by
      rw [ZHFragNode.toZHNode_xSpider, ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk,
        ZHNode.eval_mk, ZHGenKind.eval_xSpider, ZHGenKind.eval_xSpider]
      exact apply_dep_fin (T := fun m v ↦ xSpiderTensor m (if isPi then Real.pi else 0) v)
        (List.length_map _) _ _ fun i ↦ by simp [hupd_cast, σW]
    have hprod : ∀ cur,
        ((stepFragNodesZH k idx (.xSpider legs isPi) hbound).map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        (ZHFragNode.xSpider (k := k + 1) legs isPi).toZHNode.eval σW *
          (xSpiderTensor 2 0 ![σBase uIn, cur 0] *
            (xSpiderTensor 1 0 ![cur 1] * (xSpiderTensor 1 0 ![cur 2] *
              (xSpiderTensor 1 0 ![cur 3] * (xSpiderTensor 1 0 ![cur 4] *
                xSpiderTensor 1 0 ![cur 5]))))) := fun cur ↦ by
      dsimp only [stepFragNodesZH]
      rw [List.map_cons, List.prod_cons]
      exact congrArg₂ (· * ·) (hhead cur) (hpin_eval cur)
    simp_rw [hprod]
    exact pin_idle_sum_eq a (σBase uIn) _
  | hBox legs isNegOne =>
    have hhead : ∀ cur,
        (ZHFragNode.hBox (k := k) (legs.map (castWire (by omega))) isNegOne).toZHNode.eval
          (upd cur) =
        (ZHFragNode.hBox (k := k + 1) legs isNegOne).toZHNode.eval σW := fun cur ↦ by
      rw [ZHFragNode.toZHNode_hBox, ZHFragNode.toZHNode_hBox, ZHNode.eval_mk, ZHNode.eval_mk,
        ZHGenKind.eval_hBox, ZHGenKind.eval_hBox]
      exact apply_dep_fin (T := fun m v ↦ hBoxTensor m (if isNegOne then -1 else 0) v)
        (List.length_map _) _ _ fun i ↦ by simp [hupd_cast, σW]
    have hprod : ∀ cur,
        ((stepFragNodesZH k idx (.hBox legs isNegOne) hbound).map
          fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
        (ZHFragNode.hBox (k := k + 1) legs isNegOne).toZHNode.eval σW *
          (xSpiderTensor 2 0 ![σBase uIn, cur 0] *
            (xSpiderTensor 1 0 ![cur 1] * (xSpiderTensor 1 0 ![cur 2] *
              (xSpiderTensor 1 0 ![cur 3] * (xSpiderTensor 1 0 ![cur 4] *
                xSpiderTensor 1 0 ![cur 5]))))) := fun cur ↦ by
      dsimp only [stepFragNodesZH]
      rw [List.map_cons, List.prod_cons]
      exact congrArg₂ (· * ·) (hhead cur) (hpin_eval cur)
    simp_rw [hprod]
    exact pin_idle_sum_eq a (σBase uIn) _
  | zSpider legs n =>
    set q := n.ediv 2
    by_cases hm : n.emod 2 = 0
    · have hphase : (q : ℝ) * Real.pi / (2 ^ k : ℝ) = (n : ℝ) * Real.pi / (2 ^ (k + 1) : ℝ) := by
        have hn : n = 2 * q := by
          have h1 := Int.mul_ediv_add_emod n 2
          change n = 2 * (n / 2); change n % 2 = 0 at hm; omega
        have hnR : (n : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hn
        rw [hnR]; push_cast [pow_succ]; field_simp
      have hhead : ∀ cur,
          (ZHFragNode.zSpider (k := k) (legs.map (castWire (by omega))) q).toZHNode.eval
            (upd cur) =
          (ZHFragNode.zSpider (k := k + 1) legs n).toZHNode.eval σW := fun cur ↦ by
        rw [ZHFragNode.toZHNode_zSpider, ZHFragNode.toZHNode_zSpider, ZHNode.eval_mk,
          ZHNode.eval_mk, ZHGenKind.eval_zSpider, ZHGenKind.eval_zSpider, hphase]
        exact apply_dep_fin
          (T := fun m v ↦ zSpiderTensor m ((n : ℝ) * Real.pi / (2 ^ (k + 1) : ℝ)) v)
          (List.length_map _) _ _ fun i ↦ by simp [hupd_cast, σW]
      have hprod : ∀ cur,
          ((stepFragNodesZH k idx (.zSpider legs n) hbound).map
            fun fn ↦ fn.toZHNode.eval (upd cur)).prod =
          (ZHFragNode.zSpider (k := k + 1) legs n).toZHNode.eval σW *
            (xSpiderTensor 2 0 ![σBase uIn, cur 0] *
              (xSpiderTensor 1 0 ![cur 1] * (xSpiderTensor 1 0 ![cur 2] *
                (xSpiderTensor 1 0 ![cur 3] * (xSpiderTensor 1 0 ![cur 4] *
                  xSpiderTensor 1 0 ![cur 5]))))) := fun cur ↦ by
        dsimp only [stepFragNodesZH]
        simp only [hm, beq_self_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
        exact congrArg₂ (· * ·) (hhead cur) (hpin_eval cur)
      simp_rw [hprod]
      exact pin_idle_sum_eq a (σBase uIn) _
    · exact stepFragNodesZH_sum_slice_zSpider_odd k idx legs n hm hbound σBase

private def zhExtAssign {W W' m : ℕ} (σW : Fin W → Bool) (aux : Fin (1 + 6 * m) → Bool)
    (w : Fin W') : Bool :=
  if hwW : w.1 < W then σW ⟨w.1, hwW⟩
  else if hwm : w.1 - W < 1 + 6 * m then aux ⟨w.1 - W, hwm⟩
  else false

private lemma zhStep_telescope (k : ℕ) (D : ZHFragDiagram (k + 1)) (m : ℕ)
    (hm : m ≤ D.nodes.length) (σW : Fin D.numWires → Bool) :
    let W := D.numWires
    let M := D.nodes.length
    let W' := W + 1 + 6 * M
    let a : ℂ := Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ))
    (∑ aux : Fin (1 + 6 * m) → Bool,
      ((ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
          false).toZHNode.eval (zhExtAssign σW aux) *
        (((List.finRange m).flatMap fun idx ↦
            stepFragNodesZH k (W' := W') idx.1 (D.nodes[idx.1]'(Nat.lt_of_lt_of_le idx.2 hm)) (by
              have : 6 * (idx.1 + 1) ≤ 6 * M :=
                Nat.mul_le_mul_left 6 (Nat.lt_of_lt_of_le idx.2 hm)
              omega)).map
          fun fn ↦ fn.toZHNode.eval (zhExtAssign σW aux)).prod) *
        hBoxTensor 1 a (fun _ ↦
          aux ⟨if m = 0 then 0 else 1 + 6 * (m - 1), by split_ifs <;> omega⟩)) =
    ((D.nodes.take m).map fun nd ↦ nd.toZHNode.eval σW).prod := by
  intro W M W' a
  induction m with
  | zero =>
    simp only [Nat.mul_zero, ↓reduceIte, List.finRange_zero, List.flatMap_nil,
      List.map_nil, List.prod_nil, mul_one, List.take_zero]
    let e1 : (Fin (1 + 6 * 0) → Bool) ≃ Bool :=
      { toFun := fun f ↦ f 0
        invFun := fun b _ ↦ b
        left_inv := fun f ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Equiv.sum_comp e1.symm, Fintype.sum_bool]
    have head_b : ∀ b : Bool,
        (ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
          false).toZHNode.eval (zhExtAssign (m := 0) σW (e1.symm b)) = if b then 0 else 1 := by
      intro b
      simp [zhExtAssign, e1, W]
    rw [head_b true, head_b false]
    have hs_t : e1.symm true ⟨0, by omega⟩ = true := rfl
    have hs_f : e1.symm false ⟨0, by omega⟩ = false := rfl
    simp only [hs_t, hs_f, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul, zero_add,
      hBoxTensor_one]
  | succ m ih =>
    have hm_le : m ≤ M := Nat.le_of_succ_le hm
    let splitAux : (Fin (1 + 6 * (m + 1)) → Bool) ≃
        (Fin (1 + 6 * m) → Bool) × (Fin 6 → Bool) :=
      { toFun := fun aux ↦
          (fun v ↦ aux ⟨v.1, by omega⟩,
           fun r ↦ aux ⟨1 + 6 * m + r.1, by omega⟩)
        invFun := fun ⟨prev, cur⟩ v ↦
          if hv : v.1 < 1 + 6 * m then prev ⟨v.1, hv⟩
          else cur ⟨v.1 - (1 + 6 * m), by omega⟩
        left_inv := fun aux ↦ by
          ext ⟨v, hv⟩
          by_cases h : v < 1 + 6 * m
          · simp [h]
          · simp [h, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
        right_inv := fun ⟨prev, cur⟩ ↦ by
          refine Prod.ext ?_ ?_
          · ext i; simp [i.2]
          · ext i
            have hnot : ¬ (1 + 6 * m + i.1 < 1 + 6 * m) := by omega
            simp [hnot] }
    rw [← Equiv.sum_comp splitAux.symm, Fintype.sum_prod_type]
    have hbound_m : W + 1 + 6 * (m + 1) ≤ W' := by
      have : 6 * (m + 1) ≤ 6 * M := Nat.mul_le_mul_left 6 hm; omega
    have hm1_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hm1_ne, ↓reduceIte, Nat.add_sub_cancel]
    have hinner : ∀ prev : Fin (1 + 6 * m) → Bool,
        (∑ cur : Fin 6 → Bool,
          ((ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
              false).toZHNode.eval (zhExtAssign σW (splitAux.symm (prev, cur))) *
            (((List.finRange (m + 1)).flatMap fun idx ↦
                stepFragNodesZH k (W' := W') idx.1
                  (D.nodes[idx.1]'(Nat.lt_of_lt_of_le idx.2 hm)) (by
                    have : 6 * (idx.1 + 1) ≤ 6 * M :=
                      Nat.mul_le_mul_left 6 (Nat.lt_of_lt_of_le idx.2 hm)
                    omega)).map
              fun fn ↦ fn.toZHNode.eval (zhExtAssign σW (splitAux.symm (prev, cur)))).prod) *
            hBoxTensor 1 a (fun _ ↦
              splitAux.symm (prev, cur) ⟨1 + 6 * m, by omega⟩)) =
        (((ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
            false).toZHNode.eval (zhExtAssign σW prev) *
          (((List.finRange m).flatMap fun idx ↦
              stepFragNodesZH k (W' := W') idx.1
                (D.nodes[idx.1]'(Nat.lt_of_lt_of_le idx.2 hm_le)) (by
                  have : 6 * (idx.1 + 1) ≤ 6 * M :=
                    Nat.mul_le_mul_left 6 (Nat.lt_of_lt_of_le idx.2 hm_le)
                  omega)).map
            fun fn ↦ fn.toZHNode.eval (zhExtAssign σW prev)).prod) *
          hBoxTensor 1 a (fun _ ↦
            prev ⟨if m = 0 then 0 else 1 + 6 * (m - 1), by split_ifs <;> omega⟩)) *
          (D.nodes[m]'hm).toZHNode.eval σW := by
      intro prev
      let σPrev : Fin W' → Bool := zhExtAssign σW prev
      have hhead_eq : ∀ cur : Fin 6 → Bool,
          (ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
            false).toZHNode.eval (zhExtAssign σW (splitAux.symm (prev, cur))) =
          (ZHFragNode.xSpider (k := k) (numWires := W') [⟨W, by omega⟩]
            false).toZHNode.eval σPrev := by
        intro cur
        simp [σPrev, zhExtAssign, splitAux, W]
      have hsplit_prod : ∀ cur : Fin 6 → Bool,
          (((List.finRange (m + 1)).flatMap fun idx ↦
              stepFragNodesZH k (W' := W') idx.1
                (D.nodes[idx.1]'(Nat.lt_of_lt_of_le idx.2 hm)) (by
                  have : 6 * (idx.1 + 1) ≤ 6 * M :=
                    Nat.mul_le_mul_left 6 (Nat.lt_of_lt_of_le idx.2 hm)
                  omega)).map
            fun fn ↦ fn.toZHNode.eval (zhExtAssign σW (splitAux.symm (prev, cur)))).prod =
          (((List.finRange m).flatMap fun idx ↦
              stepFragNodesZH k (W' := W') idx.1
                (D.nodes[idx.1]'(Nat.lt_of_lt_of_le idx.2 hm_le)) (by
                  have : 6 * (idx.1 + 1) ≤ 6 * M :=
                    Nat.mul_le_mul_left 6 (Nat.lt_of_lt_of_le idx.2 hm_le)
                  omega)).map
            fun fn ↦ fn.toZHNode.eval σPrev).prod *
          ((stepFragNodesZH k m (D.nodes[m]'hm) hbound_m).map
            fun fn ↦ fn.toZHNode.eval
              (fun w ↦ if hw : W + 1 + 6 * m ≤ w.1 ∧ w.1 < W + 1 + 6 * m + 6 then
                cur ⟨w.1 - (W + 1 + 6 * m), by omega⟩ else σPrev w)).prod := by
        intro cur
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
          List.flatMap_singleton, List.map_append, List.prod_append]
        congr 1
        · simp only [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map]
          congr 1
          refine List.map_congr_left fun idx _ ↦ ?_
          dsimp only [Function.comp_def]
          refine stepFragNodesZH_eval_congr k idx.1 _ _ fun w hw ↦ ?_
          dsimp only [σPrev, zhExtAssign, splitAux, W]
          by_cases hwW : w.1 < D.numWires
          · rw [dite_eq_left hwW, dite_eq_left hwW]
          · have h1 : w.1 - D.numWires < 1 + 6 * m := by
              have : 6 * (idx.1 + 1) ≤ 6 * m := Nat.mul_le_mul_left 6 idx.2; omega
            have h2 : w.1 - D.numWires < 1 + 6 * (m + 1) := by omega
            rw [dite_eq_right hwW, dite_eq_left h2, dite_eq_right hwW, dite_eq_left h1]
            dsimp only [Equiv.coe_fn_symm_mk]
            rw [dite_eq_left h1]
        · refine stepFragNodesZH_eval_congr k m (D.nodes[m]'hm) hbound_m fun w hw ↦ ?_
          dsimp only [σPrev, zhExtAssign, splitAux, W]
          by_cases hwW : w.1 < D.numWires
          · have hnot : ¬ (D.numWires + 1 + 6 * m ≤ w.1 ∧ w.1 < D.numWires + 1 + 6 * m + 6) := by
              omega
            rw [dite_eq_left hwW, dite_eq_right hnot, dite_eq_left hwW]
          · have h2 : w.1 - D.numWires < 1 + 6 * (m + 1) := by omega
            rw [dite_eq_right hwW, dite_eq_left h2]
            dsimp only [Equiv.coe_fn_symm_mk]
            by_cases h1 : w.1 - D.numWires < 1 + 6 * m
            · have hnot : ¬ (D.numWires + 1 + 6 * m ≤ w.1 ∧ w.1 < D.numWires + 1 + 6 * m + 6) := by
                omega
              rw [dite_eq_left h1, dite_eq_right hnot, dite_eq_right hwW, dite_eq_left h1]
            · have hge : D.numWires + 1 + 6 * m ≤ w.1 ∧ w.1 < D.numWires + 1 + 6 * m + 6 := by
                omega
              rw [dite_eq_right h1, dite_eq_left hge]
              exact congrArg cur (Fin.ext (by dsimp only; omega))
      have hlast_cur0 : ∀ cur : Fin 6 → Bool,
          splitAux.symm (prev, cur) ⟨1 + 6 * m, by omega⟩ = cur 0 := by
        intro cur; simp [splitAux]
      simp_rw [hhead_eq, hsplit_prod, hlast_cur0]
      have hassoc : ∀ (P Q R S : ℂ), (P * (Q * R)) * S = (P * Q) * (R * S) :=
        fun P Q R S ↦ by rw [← mul_assoc, mul_assoc (P * Q)]
      simp_rw [hassoc]
      rw [← Finset.mul_sum]
      have hslice := stepFragNodesZH_sum_slice k m (D.nodes[m]'hm) hbound_m σPrev
      dsimp only at hslice
      rw [hslice]
      have hσW_eq : (fun i : Fin W ↦ σPrev ⟨i.1, by omega⟩) = σW := by
        ext i; dsimp only [σPrev, zhExtAssign]; rw [dite_eq_left i.2]
      have hu_eq : σPrev ⟨if m = 0 then D.numWires else D.numWires + 1 + 6 * (m - 1), by
          split_ifs <;> omega⟩ =
          prev ⟨if m = 0 then 0 else 1 + 6 * (m - 1), by split_ifs <;> omega⟩ := by
        by_cases hm0 : m = 0
        · subst hm0
          change zhExtAssign σW prev ⟨D.numWires, by omega⟩ = prev ⟨0, by omega⟩
          dsimp only [zhExtAssign]
          rw [dite_eq_right (lt_irrefl D.numWires)]
          have h0 : D.numWires - D.numWires < 1 + 6 * 0 := by omega
          rw [dite_eq_left h0]
          exact congrArg prev (Fin.ext (by simp))
        · dsimp only [σPrev, zhExtAssign]
          simp only [hm0, ↓reduceIte]
          have hnot : ¬ (D.numWires + 1 + 6 * (m - 1) < D.numWires) := by omega
          have hlt : D.numWires + 1 + 6 * (m - 1) - D.numWires < 1 + 6 * m := by omega
          rw [dite_eq_right hnot, dite_eq_left hlt]
          exact congrArg prev (Fin.ext (by dsimp only; omega))
      rw [hσW_eq, hu_eq, ← mul_assoc, mul_right_comm _ _ (hBoxTensor 1 a _)]
    simp_rw [hinner, ← Finset.sum_mul, ih hm_le, List.take_succ_eq_append_getElem hm,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- **Step Evaluation Identity (`Lemma 8`, `qpl_paper.tex:508–524`)**: for every scalar diagram
`D : ZHFragDiagram (k + 1)`, if `(D₁, D₂) = zhStepDiagrams k D`, then
`⟦D⟧ = ⟦D₁⟧ + exp(iπ / 2^{k+1}) ⟦D₂⟧`. -/
theorem zhStepDiagrams_eval_eq (k : ℕ) (D : ZHFragDiagram (k + 1)) :
    (zhStepDiagrams k D).1.toZHDiagram.eval +
      Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ)) *
        (zhStepDiagrams k D).2.toZHDiagram.eval =
    D.toZHDiagram.eval := by
  set W := D.numWires
  set M := D.nodes.length
  set W' := W + 1 + 6 * M
  set a : ℂ := Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ))
  let uFinal : Fin W' := ⟨if M = 0 then W else W + 1 + 6 * (M - 1), by
    dsimp only [W']; split_ifs <;> omega⟩
  let coreFragNodes : List (ZHFragNode k W') :=
    .xSpider [⟨W, by dsimp only [W']; omega⟩] false ::
      ((List.finRange M).flatMap fun idx ↦
        stepFragNodesZH k idx.1 D.nodes[idx.1] (by
          dsimp only [W']
          have : 6 * (idx.1 + 1) ≤ 6 * M := Nat.mul_le_mul_left 6 idx.2
          omega))
  have hraw_core :
      (((true, false), ([W], (0, false))) ::
        ((List.range M).flatMap fun idx ↦
          stepRawNodesZH W idx
            ((D.nodes.map rawOfZHFragNode).getD idx ((false, false), ([], (0, false)))))) =
      coreFragNodes.map rawOfZHFragNode := by
    simp only [coreFragNodes, List.map_cons, rawOfZHFragNode_xSpider, List.map_flatMap]
    congr 1
    rw [← map_val_finRange M, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun idx _ ↦ ?_)
    have hget : (D.nodes.map rawOfZHFragNode).getD idx.1 ((false, false), ([], (0, false))) =
        rawOfZHFragNode D.nodes[idx.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx.2]
      rfl
    rw [hget]
    exact stepRawNodesZH_eq_map k idx.1 D.nodes[idx.1] _
  have hD1 : (zhStepDiagrams k D).1 =
      ⟨W', coreFragNodes ++ [.xSpider [uFinal] false]⟩ := by
    unfold zhStepDiagrams zhStepRaw; rw [rawOfZHFragDiagram_eq]; dsimp only
    simp only [List.length_map]
    change zhFragDiagramOfRaw k (W', _ ++ [((true, false), ([uFinal.1], (0, false)))]) = _
    rw [hraw_core]
    have htail : [((true, false), ([uFinal.1], (0, false)))] =
        ([ZHFragNode.xSpider (k := k) [uFinal] false]).map rawOfZHFragNode := rfl
    rw [htail, ← List.map_append]
    exact zhFragDiagramOfRaw_map_rawOfZHFragNode k W' _
  have hD2 : (zhStepDiagrams k D).2 =
      ⟨W', coreFragNodes ++ [.xSpider [uFinal] true]⟩ := by
    unfold zhStepDiagrams zhStepRaw; rw [rawOfZHFragDiagram_eq]; dsimp only
    simp only [List.length_map]
    change zhFragDiagramOfRaw k (W', _ ++ [((true, false), ([uFinal.1], (0, true)))]) = _
    rw [hraw_core]
    have htail : [((true, false), ([uFinal.1], (0, true)))] =
        ([ZHFragNode.xSpider (k := k) [uFinal] true]).map rawOfZHFragNode := rfl
    rw [htail, ← List.map_append]
    exact zhFragDiagramOfRaw_map_rawOfZHFragNode k W' _
  rw [hD1, hD2]
  simp only [ZHFragDiagram.toZHDiagram_eq, ZHDiagram.eval_eq_sum, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcombine_tail : ∀ σ : Fin W' → Bool,
      ((coreFragNodes.map fun fn ↦ fn.toZHNode.eval σ).prod *
        (ZHFragNode.xSpider (k := k) [uFinal] false).toZHNode.eval σ) +
      a * ((coreFragNodes.map fun fn ↦ fn.toZHNode.eval σ).prod *
        (ZHFragNode.xSpider (k := k) [uFinal] true).toZHNode.eval σ) =
      (coreFragNodes.map fun fn ↦ fn.toZHNode.eval σ).prod *
        hBoxTensor 1 a (fun _ ↦ σ uFinal) := by
    intro σ
    rw [ZHFragNode.toZHNode_xSpider, ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk, ZHNode.eval_mk]
    dsimp only [List.length_singleton]
    cases h : σ uFinal
    · simp [h]
    · simp [h]; ring
  simp_rw [List.map_map, Function.comp_def, hcombine_tail]
  let splitAll : (Fin W' → Bool) ≃ (Fin W → Bool) × (Fin (1 + 6 * M) → Bool) :=
    { toFun := fun σ ↦
        (fun i ↦ σ ⟨i.1, by dsimp only [W']; omega⟩,
         fun v ↦ σ ⟨W + v.1, by dsimp only [W']; omega⟩)
      invFun := fun ⟨σW, aux⟩ w ↦ zhExtAssign σW aux w
      left_inv := fun σ ↦ by
        ext ⟨w, hw⟩
        by_cases h : w < W
        · simp [zhExtAssign, h]
        · have hsub : w - W < 1 + 6 * M := by dsimp only [W'] at hw; omega
          simp [zhExtAssign, h, hsub, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
      right_inv := fun ⟨σW, aux⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext i; simp [zhExtAssign, i.2]
        · ext i
          have hnot : ¬ (W + i.1 < W) := by omega
          simp [zhExtAssign, hnot, i.2] }
  rw [← Equiv.sum_comp splitAll.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σW _ ↦ ?_
  have hM := zhStep_telescope k D M le_rfl σW
  dsimp only at hM
  rw [List.take_of_length_le le_rfl] at hM
  rw [← hM]
  refine Finset.sum_congr rfl fun aux _ ↦ ?_
  have huF : splitAll.symm (σW, aux) uFinal =
      aux ⟨if M = 0 then 0 else 1 + 6 * (M - 1), by split_ifs <;> omega⟩ := by
    change zhExtAssign σW aux uFinal = _
    by_cases hM0 : M = 0
    · have hu_val : uFinal.1 = W := by simp [uFinal, hM0]
      dsimp only [zhExtAssign]
      have hnot : ¬ (uFinal.1 < W) := by omega
      have hlt : uFinal.1 - W < 1 + 6 * M := by omega
      rw [dite_eq_right hnot, dite_eq_left hlt]
      exact congrArg aux (Fin.ext (by simp [hu_val, hM0]))
    · have hu_val : uFinal.1 = W + 1 + 6 * (M - 1) := by simp [uFinal, hM0]
      dsimp only [zhExtAssign]
      have hnot : ¬ (uFinal.1 < W) := by omega
      have hlt : uFinal.1 - W < 1 + 6 * M := by omega
      rw [dite_eq_right hnot, dite_eq_left hlt]
      exact congrArg aux (Fin.ext (by simp [hu_val, hM0]; omega))
  rw [huF]
  rfl

/-- Interleave two `2^k`-dimensional cyclotomic coordinate vectors `(c₁, c₂)` into the unique
`2^{k+1}`-dimensional coordinate vector representing
`evalCyclo k c₁ + exp(iπ / 2^{k+1}) * evalCyclo k c₂`. -/
def interleaveCyclo (k : ℕ) (c₁ c₂ : Fin (2 ^ k) → ℤ) : Fin (2 ^ (k + 1)) → ℤ :=
  fun t ↦
    have ht : t.1 / 2 < 2 ^ k := by
      have ht2 : t.1 < 2 ^ (k + 1) := t.2
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      omega
    if t.1 % 2 = 0 then c₁ ⟨t.1 / 2, ht⟩ else c₂ ⟨t.1 / 2, ht⟩

private lemma evalCyclo_interleaveCyclo (k : ℕ) (c₁ c₂ : Fin (2 ^ k) → ℤ) :
    evalCyclo (k + 1) (interleaveCyclo k c₁ c₂) =
      evalCyclo k c₁ +
        Complex.exp (Complex.I * Real.pi / (2 ^ (k + 1) : ℝ)) * evalCyclo k c₂ := by
  let parityEquiv : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun s ↦ match s with
        | .inl j => ⟨2 * j.1, by have hj : j.1 < 2 ^ k := j.2; rw [pow_succ]; omega⟩
        | .inr j => ⟨2 * j.1 + 1, by have hj : j.1 < 2 ^ k := j.2; rw [pow_succ]; omega⟩
      invFun := fun t ↦
        have ht : t.1 / 2 < 2 ^ k := by
          have ht2 : t.1 < 2 ^ (k + 1) := t.2
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
          omega
        if t.1 % 2 = 0 then .inl ⟨t.1 / 2, ht⟩ else .inr ⟨t.1 / 2, ht⟩
      left_inv := fun s ↦ by
        rcases s with j | j <;> simp [Nat.mul_add_div]
      right_inv := fun ⟨t, ht⟩ ↦ by
        by_cases h : t % 2 = 0
        · simp only [h, ↓reduceIte]; ext; dsimp; omega
        · simp only [h, ↓reduceIte]; ext; dsimp; omega }
  rw [evalCyclo_eq_sum, evalCyclo_eq_sum, evalCyclo_eq_sum]
  rw [← Equiv.sum_comp parityEquiv, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [parityEquiv, Equiv.coe_fn_mk, interleaveCyclo, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    congr 2; push_cast [pow_succ]; field_simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
    have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp only [parityEquiv, Equiv.coe_fn_mk, interleaveCyclo, hmod, one_ne_zero, ↓reduceIte, hdiv]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast [pow_succ]; field_simp; ring

/-- Exact coordinate specification of `zhStepDiagrams` (**Lemma 8**). -/
theorem zhStepDiagrams_spec (k : ℕ) (D : ZHFragDiagram (k + 1)) :
    evalZHFragCyclo (k + 1) D =
      interleaveCyclo k (evalZHFragCyclo k (zhStepDiagrams k D).1)
        (evalZHFragCyclo k (zhStepDiagrams k D).2) := by
  symm
  rw [evalZHFragCyclo_eq_iff, evalCyclo_interleaveCyclo,
    evalCyclo_evalZHFragCyclo, evalCyclo_evalZHFragCyclo]
  exact zhStepDiagrams_eval_eq k D

private lemma computableInPolyTime_zhStepDiagrams (k : ℕ) :
    ComputableInPolyTime (zhStepDiagrams k) (encZHFragDiagram (k + 1))
      (encPair (encZHFragDiagram k) (encZHFragDiagram k)) := by
  have hstepR : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × RawZHNode ↦ stepRawNodesZH p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRawZHNode) (encList encRawZHNode) := by
    have hm2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × RawZHNode ↦ (p.2.2.2.1.emod 2 == 0))
        (encPair (encPair encUnary encUnary) encRawZHNode) encBool := by
      have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × RawZHNode ↦ p.2.2.2.1.emod 2)
          (encPair (encPair encUnary encUnary) encRawZHNode) encIntBin := by fun_prop
      exact polyTime_congr
        (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
        fun p ↦ by simp [beq_eq_decide]
    have hdiv2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × RawZHNode ↦ p.2.2.2.1.ediv 2)
        (encPair (encPair encUnary encUnary) encRawZHNode) encIntBin := by fun_prop
    have hfn_step : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × RawZHNode ↦
          let W := p.1.1; let idx := p.1.2; let rn := p.2
          let base := W + 1 + 6 * idx
          let uIn := if decide (idx = 0) then W else W + 1 + 6 * (idx - 1)
          let uOut := base; let wOdd := base + 1; let z := base + 2
          let nx₁ := base + 3; let nx₂ := base + 4; let nz := base + 5
          let pinIdle : List RawZHNode :=
            [((true, false), ([uIn, uOut], (0, false))),
             ((true, false), ([wOdd], (0, false))),
             ((true, false), ([z], (0, false))),
             ((true, false), ([nx₁], (0, false))),
             ((true, false), ([nx₂], (0, false))),
             ((true, false), ([nz], (0, false)))]
          if rn.1.1 then rn :: pinIdle
          else
            let q := rn.2.2.1.ediv 2
            if rn.2.2.1.emod 2 == 0 then
              ((false, false), (rn.2.1, (q, false))) :: pinIdle
            else if rn.2.1.isEmpty then
              ((false, false), ([wOdd], (q, false))) ::
                magicCopyRawNodes uIn wOdd uOut z nx₁ nx₂ nz
            else
              ((false, false), (rn.2.1, (q, false))) ::
                ((true, false), ([wOdd], (0, false))) ::
                magicCopyRawNodes uIn (rn.2.1.headD 0) uOut z nx₁ nx₂ nz)
        (encPair (encPair encUnary encUnary) encRawZHNode) (encList encRawZHNode) := by
      unfold magicCopyRawNodes
      fun_prop
    refine polyTime_congr hfn_step fun ⟨⟨W, idx⟩, ⟨⟨b1, b2⟩, ⟨vs, ⟨n, fl⟩⟩⟩⟩ ↦ ?_
    cases b1 <;> rcases vs with _ | ⟨w₀, rest⟩ <;> simp [stepRawNodesZH]
  have hgetRN : ComputableInPolyTime
      (fun p : (ℕ × List RawZHNode) × ℕ ↦
        p.1.2.getD p.2 ((false, false), ([], (0, false))))
      (encPair encRawZHDiagram encUnary) encRawZHNode := by
    have hdrop : ComputableInPolyTime
        (fun p : (ℕ × List RawZHNode) × ℕ ↦ p.1.2.drop p.2)
        (encPair encRawZHDiagram encUnary) (encList encRawZHNode) := by fun_prop
    exact polyTime_congr
      ((ComputableInPolyTime.headD (encA := encRawZHNode)
        (((false, false), ([], (0, false))) : RawZHNode)).comp hdrop)
      fun p ↦ headD_drop_eq_getD p.1.2 p.2 _
  have hperIdx : ComputableInPolyTime
      (fun p : (ℕ × List RawZHNode) × ℕ ↦
        stepRawNodesZH p.1.1 p.2 (p.1.2.getD p.2 ((false, false), ([], (0, false)))))
      (encPair encRawZHDiagram encUnary) (encList encRawZHNode) :=
    polyTime_congr
      (hstepR.comp (((((ComputableInPolyTime.fst encUnary (encList encRawZHNode)).comp
        (ComputableInPolyTime.fst encRawZHDiagram encUnary)).prod
          (ComputableInPolyTime.snd encRawZHDiagram encUnary))).prod hgetRN))
      fun _ ↦ rfl
  have hflat : ComputableInPolyTime
      (fun raw : ℕ × List RawZHNode ↦
        (List.range raw.2.length).flatMap fun idx ↦
          stepRawNodesZH raw.1 idx (raw.2.getD idx ((false, false), ([], (0, false)))))
      encRawZHDiagram (encList encRawZHNode) := by
    have hrng : ComputableInPolyTime (fun raw : ℕ × List RawZHNode ↦ List.range raw.2.length)
        encRawZHDiagram (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.flatMapWith hperIdx ComputableInPolyTime.id' hrng
  have hzhRaw : ComputableInPolyTime zhStepRaw encRawZHDiagram
      (encPair encRawZHDiagram encRawZHDiagram) := by
    unfold zhStepRaw
    have hbase : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          ((true, false), ([raw.1], (0, false))) ::
            ((List.range raw.2.length).flatMap fun idx ↦
              stepRawNodesZH raw.1 idx (raw.2.getD idx ((false, false), ([], (0, false))))))
        encRawZHDiagram (encList encRawZHNode) := by
      have hh : ComputableInPolyTime
          (fun raw : ℕ × List RawZHNode ↦ [((true, false), ([raw.1], ((0 : ℤ), false)))])
          encRawZHDiagram (encList encRawZHNode) := by fun_prop
      exact polyTime_congr ((polyTime_listAppend encRawZHNode).comp (hh.prod hflat))
        fun _ ↦ by simp
    have huF : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          if decide (raw.2.length = 0) then raw.1 else raw.1 + 1 + 6 * (raw.2.length - 1))
        encRawZHDiagram encUnary := by fun_prop
    have hW' : ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦ raw.1 + 1 + 6 * raw.2.length)
        encRawZHDiagram encUnary := by fun_prop
    have ht : ∀ b : Bool, ComputableInPolyTime
        (fun raw : ℕ × List RawZHNode ↦
          [((true, false),
            ([if decide (raw.2.length = 0) then raw.1
              else raw.1 + 1 + 6 * (raw.2.length - 1)], ((0 : ℤ), b)))])
        encRawZHDiagram (encList encRawZHNode) := fun b ↦ by fun_prop
    have hp1 := hW'.prod ((polyTime_listAppend encRawZHNode).comp (hbase.prod (ht false)))
    have hp2 := hW'.prod ((polyTime_listAppend encRawZHNode).comp (hbase.prod (ht true)))
    exact polyTime_congr (hp1.prod hp2) fun raw ↦ by simp
  have hraw := hzhRaw.comp (computableInPolyTime_rawOfZHFragDiagram (k + 1))
  exact ((computableInPolyTime_zhFragDiagramOfRaw k).comp
    ((ComputableInPolyTime.fst _ _).comp hraw)).prod
    ((computableInPolyTime_zhFragDiagramOfRaw k).comp
      ((ComputableInPolyTime.snd _ _).comp hraw))

private lemma polyTime_interleaveIntLists :
    ∀ N : ℕ, ComputableInPolyTime
      (fun q : List ℤ × List ℤ ↦
        (List.range (2 * N)).map fun t ↦
          if t % 2 = 0 then q.1.getD (t / 2) 0 else q.2.getD (t / 2) 0)
      (encPair (encList encIntBin) (encList encIntBin)) (encList encIntBin)
  | 0 => ComputableInPolyTime.const []
  | m + 1 => by
    have ih := polyTime_interleaveIntLists m
    have hget1 : ComputableInPolyTime (fun q : List ℤ × List ℤ ↦ q.1.getD m 0)
        (encPair (encList encIntBin) (encList encIntBin)) encIntBin := by
      have hm : ComputableInPolyTime (fun _ : List ℤ × List ℤ ↦ m)
          (encPair (encList encIntBin) (encList encIntBin)) encUnary :=
        ComputableInPolyTime.const m
      have hdr : ComputableInPolyTime (fun q : List ℤ × List ℤ ↦ q.1.drop m)
          (encPair (encList encIntBin) (encList encIntBin)) (encList encIntBin) := by fun_prop
      exact polyTime_congr ((ComputableInPolyTime.headD (encA := encIntBin) (0 : ℤ)).comp hdr)
        fun q ↦ headD_drop_eq_getD q.1 m 0
    have hget2 : ComputableInPolyTime (fun q : List ℤ × List ℤ ↦ q.2.getD m 0)
        (encPair (encList encIntBin) (encList encIntBin)) encIntBin := by
      have hm : ComputableInPolyTime (fun _ : List ℤ × List ℤ ↦ m)
          (encPair (encList encIntBin) (encList encIntBin)) encUnary :=
        ComputableInPolyTime.const m
      have hdr : ComputableInPolyTime (fun q : List ℤ × List ℤ ↦ q.2.drop m)
          (encPair (encList encIntBin) (encList encIntBin)) (encList encIntBin) := by fun_prop
      exact polyTime_congr ((ComputableInPolyTime.headD (encA := encIntBin) (0 : ℤ)).comp hdr)
        fun q ↦ headD_drop_eq_getD q.2 m 0
    have hpair : ComputableInPolyTime
        (fun q : List ℤ × List ℤ ↦ [q.1.getD m 0, q.2.getD m 0])
        (encPair (encList encIntBin) (encList encIntBin)) (encList encIntBin) := by fun_prop
    refine polyTime_congr ((polyTime_listAppend encIntBin).comp (ih.prod hpair)) fun q ↦ ?_
    have hr : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hr, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    have hm1 : (2 * m + 1) % 2 = 1 := by omega
    have hd1 : (2 * m + 1) / 2 = m := by omega
    simp [hm1, hd1]

private lemma stepRawNodesZH_length_le (W idx : ℕ) (rn : RawZHNode) :
    (stepRawNodesZH W idx rn).length ≤ 10 := by
  by_cases h1 : rn.1.1 = true
  · simp [stepRawNodesZH, h1]
  · by_cases h2 : (rn.2.2.1.emod 2 == 0) = true
    · simp [stepRawNodesZH, h1, h2]
    · rcases hvs : rn.2.1 with _ | ⟨w₀, rest⟩ <;>
        simp [stepRawNodesZH, magicCopyRawNodes, h1, h2, hvs]

/-- **Lemma 8 (, `qpl_paper.tex:508–524`)**: polynomial-time
functional Turing reduction from `Eval-ZH_{π/2^{k+1}}` (`evalZHFragCyclo (k + 1)`) to
`Eval-ZH_{π/2^k}` (`evalZHFragCyclo k`). -/
theorem evalZHFrag_step_funcTuringReducible (k : ℕ) :
    PolyTimeFuncTuringReducible
      (encZHFragDiagram (k + 1)) (encCycloVec (k + 1))
      (encZHFragDiagram k) (encCycloVec k)
      (evalZHFragCyclo (k + 1)) (evalZHFragCyclo k) := by
  let queries (D : ZHFragDiagram (k + 1)) : List (ZHFragDiagram k) :=
    let (D₁, D₂) := zhStepDiagrams k D
    [D₁, D₂]
  let bound (D : ZHFragDiagram (k + 1)) : ℕ :=
    2 ^ k * (2 * (D.numWires + 1 + 16 * D.nodes.length + 5) + 2) + 2
  let zeroK : Fin (2 ^ k) → ℤ := fun _ ↦ 0
  let combine (p : ZHFragDiagram (k + 1) × List (Fin (2 ^ k) → ℤ)) : Fin (2 ^ (k + 1)) → ℤ :=
    interleaveCyclo k (p.2.getD 0 zeroK) (p.2.getD 1 zeroK)
  have hstep := computableInPolyTime_zhStepDiagrams k
  have hq1 := (ComputableInPolyTime.fst _ _).comp hstep
  have hq2 := (ComputableInPolyTime.snd _ _).comp hstep
  have hqueries : ComputableInPolyTime queries (encZHFragDiagram (k + 1))
      (encList (encZHFragDiagram k)) := by
    dsimp [queries]; fun_prop
  have hbound : ComputableInPolyTime bound (encZHFragDiagram (k + 1)) encUnary := by
    have hraw := computableInPolyTime_rawOfZHFragDiagram (k + 1)
    have hW : ComputableInPolyTime ZHFragDiagram.numWires (encZHFragDiagram (k + 1)) encUnary :=
      (ComputableInPolyTime.fst _ _).comp hraw
    have hM : ComputableInPolyTime (fun D : ZHFragDiagram (k + 1) ↦ D.nodes.length)
        (encZHFragDiagram (k + 1)) encUnary := by
      have hl := (ComputableInPolyTime.length encRawZHNode).comp
        ((ComputableInPolyTime.snd _ _).comp hraw)
      exact polyTime_congr hl fun D ↦ by simp [rawOfZHFragDiagram_eq]
    have hc2k : ComputableInPolyTime (fun _ : ZHFragDiagram (k + 1) ↦ 2 ^ k)
        (encZHFragDiagram (k + 1)) encUnary := ComputableInPolyTime.const (2 ^ k)
    dsimp [bound]; fun_prop
  have hcombine : ComputableInPolyTime combine
      (encPair (encZHFragDiagram (k + 1)) (encList (encCycloVec k))) (encCycloVec (k + 1)) := by
    have hans : ComputableInPolyTime
        (fun p : ZHFragDiagram (k + 1) × List (Fin (2 ^ k) → ℤ) ↦ p.2.map List.ofFn)
        (encPair (encZHFragDiagram (k + 1)) (encList (encCycloVec k)))
        (encList (encList encIntBin)) :=
      (ComputableInPolyTime.snd _ _).of_enc_eq fun p ↦ by
        simp [encList, Function.comp_def, encCycloVec_eq_encList, List.flatMap_map]
    have ha0 : ComputableInPolyTime
        (fun p : ZHFragDiagram (k + 1) × List (Fin (2 ^ k) → ℤ) ↦
          (p.2.map List.ofFn).headD [])
        (encPair (encZHFragDiagram (k + 1)) (encList (encCycloVec k)))
        (encList encIntBin) :=
      (ComputableInPolyTime.headD (encA := encList encIntBin) ([] : List ℤ)).comp hans
    have ha1 : ComputableInPolyTime
        (fun p : ZHFragDiagram (k + 1) × List (Fin (2 ^ k) → ℤ) ↦
          (p.2.map List.ofFn).tail.headD [])
        (encPair (encZHFragDiagram (k + 1)) (encList (encCycloVec k)))
        (encList encIntBin) := by
      have htl : ComputableInPolyTime (fun xs : List (List ℤ) ↦ xs.tail)
          (encList (encList encIntBin)) (encList (encList encIntBin)) := by fun_prop
      exact polyTime_congr
        ((ComputableInPolyTime.headD (encA := encList encIntBin) ([] : List ℤ)).comp
          (htl.comp hans))
        fun _ ↦ rfl
    have hint := polyTime_congr ((polyTime_interleaveIntLists (2 ^ k)).comp (ha0.prod ha1))
      fun _ ↦ rfl
    refine hint.of_enc_eq fun p ↦ ?_
    change encList encIntBin (List.ofFn (combine p)) = encList encIntBin _
    congr 1
    dsimp only [Function.comp_def]
    have hlen_eq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hget_vec : ∀ (idx : ℕ) (j : Fin (2 ^ k)),
        (((p.2.map List.ofFn).drop idx).headD []).getD j.1 0 = (p.2.getD idx zeroK) j := by
      intro idx j
      rw [headD_drop_eq_getD]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hp : p.2[idx]? with
      | none => simp [zeroK]
      | some c => simp [j.2]
    refine List.ext_getElem (by simp [hlen_eq]) fun t ht1 ht2 ↦ ?_
    have ht_bound : t < 2 * 2 ^ k := by simpa [hlen_eq] using ht1
    have ht_half : t / 2 < 2 ^ k := by omega
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, combine, interleaveCyclo]
    have h0_eq := hget_vec 0 ⟨t / 2, ht_half⟩
    have h1_eq := hget_vec 1 ⟨t / 2, ht_half⟩
    simp only [List.drop_zero] at h0_eq
    simp only [List.drop_one] at h1_eq
    by_cases hm : t % 2 = 0
    · rw [ite_eq_left hm, ite_eq_left hm, h0_eq]
    · rw [ite_eq_right hm, ite_eq_right hm, h1_eq]
  refine PolyTimeFuncTuringReducible.of_batchQueries (cycloVecDecoder k) queries bound combine
    hqueries hbound hcombine ?_ ?_
  · intro D D' hD'
    have hflat_len : ∀ (M' : ℕ) (f : ℕ → RawZHNode),
        (((List.range M').flatMap fun idx ↦ stepRawNodesZH D.numWires idx (f idx))).length ≤
          10 * M' := by
      intro M' f
      induction M' with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
        have := stepRawNodesZH_length_le D.numWires m (f m)
        have := ih
        omega
    have hsz : ∀ b : Bool,
        let raw := rawOfZHFragDiagram (k + 1) D
        let uF := if raw.2.length = 0 then raw.1 else raw.1 + 1 + 6 * (raw.2.length - 1)
        let dummyRN : RawZHNode := ((false, false), ([], (0, false)))
        let dK := zhFragDiagramOfRaw k
          (raw.1 + 1 + 6 * raw.2.length,
           (((true, false), ([raw.1], (0, false))) ::
             ((List.range raw.2.length).flatMap fun idx ↦
               stepRawNodesZH raw.1 idx (raw.2.getD idx dummyRN))) ++
             [((true, false), ([uF], (0, b)))])
        dK.numWires + dK.nodes.length ≤ D.numWires + 1 + 16 * D.nodes.length + 2 := by
      intro b
      simp only [rawOfZHFragDiagram_eq, zhFragDiagramOfRaw_eq, List.length_map, List.length_append,
        List.length_cons, List.length_nil]
      have hfl := hflat_len D.nodes.length
        (fun idx ↦ (D.nodes.map rawOfZHFragNode).getD idx ((false, false), ([], (0, false))))
      omega
    simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at hD'
    rcases hD' with rfl | rfl
    · refine (length_encCycloVec_evalZHFragCyclo_le k _).trans ?_
      have h1 := hsz false
      dsimp only [zhStepDiagrams, zhStepRaw] at h1 ⊢
      dsimp only [bound]
      nlinarith [Nat.one_le_two_pow (n := k)]
    · refine (length_encCycloVec_evalZHFragCyclo_le k _).trans ?_
      have h2 := hsz true
      dsimp only [zhStepDiagrams, zhStepRaw] at h2 ⊢
      dsimp only [bound]
      nlinarith [Nat.one_le_two_pow (n := k)]
  · intro D
    simpa [combine, queries] using (zhStepDiagrams_spec k D).symm

/-! ### Theorem 5: `FP^#P`-Completeness of `Eval-ZH_{π/2^k}` for All `k ≥ 0` -/

/-- `Eval-ZH_{π/2^k}` belongs to `FP^#P` for every `k ≥ 0` (by induction on `k` from **Theorem 4**
and **Lemma 8**). -/
theorem evalZHFrag_mem_FPWithSharpPOracle (k : ℕ) :
    evalZHFragCyclo k ∈ FPWithSharpPOracle (encZHFragDiagram k) (encCycloVec k) := by
  induction k with
  | zero => exact evalZHPi_mem_FPWithSharpPOracle
  | succ k ih =>
    exact FPWithSharpPOracle.of_funcTuringReducible
      (cycloVecDecoder (k + 1)) (zhFragDiagramDecoder k)
      (evalZHFrag_step_funcTuringReducible k) ih

/-- **Theorem 5 (`qpl_paper.tex:526–528`)**: `Eval-ZH_{π/2^k}` is `FP^#P`-complete for every
`k ≥ 0`. -/
theorem evalZHFrag_fpWithSharpPComplete (k : ℕ) :
    FPWithSharpPComplete (encZHFragDiagram k) (encCycloVec k) (evalZHFragCyclo k) :=
  ⟨evalZHFrag_mem_FPWithSharpPOracle k,
   FPWithSharpPHard.of_sharpSAT_reducible (sharpSAT_funcTuringReducible_evalZHFrag k)⟩

/-! ### Non-Vacuity Witness: Clifford+T (`k = 2`, `ZH_{π/4}`) Scalar Diagram -/

/-- Non-degenerate scalar diagram in `ZH_{π/4}` (`k = 2`, the Clifford+T fragment) consisting of a
`2`-legged `π/4` Z-spider contracted against a `2`-legged `(-1)`-labeled H-box across two internal
wires, evaluating to `1 - exp(iπ/4)` (`![1, -1, 0, 0]` in the cyclotomic power basis). -/
def cliffordTDiagramWitness : ZHFragDiagram 2 where
  numWires := 2
  nodes := [.zSpider [0, 1] 1, .hBox [0, 1] true]

/-- Non-vacuity witness confirming `cliffordTDiagramWitness` lies in `ZH_{π/4}` and evaluates to the
exact non-trivial cyclotomic coordinate vector `![1, -1, 0, 0]`. -/
theorem cliffordTDiagramWitness_spec :
    cliffordTDiagramWitness.toZHDiagram.InFragment 2 ∧
      cliffordTDiagramWitness.toZHDiagram.eval =
        1 - Complex.exp (Complex.I * Real.pi / 4) ∧
      evalZHFragCyclo 2 cliffordTDiagramWitness = ![1, -1, 0, 0] := by
  have heval : cliffordTDiagramWitness.toZHDiagram.eval =
      1 - Complex.exp (Complex.I * Real.pi / 4) := by
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun σ ↦ (σ 0, σ 1)
        invFun := fun ⟨b0, b1⟩ i ↦ if i.1 = 0 then b0 else b1
        left_inv := fun σ ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    dsimp only [cliffordTDiagramWitness]
    rw [ZHFragDiagram.toZHDiagram_eq, ZHDiagram.eval_eq_sum]
    simp only [ZHFragNode.toZHNode_zSpider, ZHFragNode.toZHNode_hBox, ZHNode.eval_mk,
      ZHGenKind.eval_zSpider, ZHGenKind.eval_hBox, List.map, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil]
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp only [Nat.reduceAdd, Fintype.sum_bool, zSpiderTensor_two, hBoxTensor_two, e2,
      Equiv.coe_fn_symm_mk]
    norm_num
    ring_nf
  refine ⟨toZHDiagram_inFragment 2 cliffordTDiagramWitness, heval, ?_⟩
  refine ((evalZHFragCyclo_eq_iff (k := 2) (D := cliffordTDiagramWitness)
    (c := ![1, -1, 0, 0])).mpr ?_).symm
  rw [heval]
  exact (Fin.sum_univ_four fun j : Fin 4 ↦
    ((![1, -1, 0, 0] : Fin 4 → ℤ) j : ℂ) *
      Complex.exp (Complex.I * Real.pi * (j.1 : ℝ) / (2 ^ 2 : ℝ))).trans (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    norm_num
    ring_nf)

end Papers.arxiv_2304_02524

end
