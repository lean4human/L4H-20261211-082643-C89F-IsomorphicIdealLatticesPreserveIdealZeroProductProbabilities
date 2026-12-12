import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

namespace IdealZeroProduct

abbrev F := ZMod 2
abbrev V := F × F × F × F
abbrev W := F × F

def Model (_split : Bool) := F × V × W

instance (split : Bool) : Fintype (Model split) :=
  inferInstanceAs (Fintype (F × V × W))

instance (split : Bool) : DecidableEq (Model split) :=
  inferInstanceAs (DecidableEq (F × V × W))

instance (split : Bool) : AddCommGroup (Model split) :=
  inferInstanceAs (AddCommGroup (F × V × W))

def pairing (split : Bool) (u v : V) : W :=
  let u₀ := u.1
  let u₁ := u.2.1
  let u₂ := u.2.2.1
  let u₃ := u.2.2.2
  let v₀ := v.1
  let v₁ := v.2.1
  let v₂ := v.2.2.1
  let v₃ := v.2.2.2
  if split then
    (u₀ * v₀ + u₁ * v₁ + u₂ * v₂ + u₃ * v₃,
     u₀ * v₁ + u₁ * v₀ + u₁ * v₁ + u₂ * v₃ + u₃ * v₂ + u₃ * v₃)
  else
    (u₀ * v₀ + u₁ * v₃ + u₂ * v₂ + u₃ * v₁,
     u₀ * v₁ + u₁ * v₀ + u₁ * v₃ + u₂ * v₂ + u₂ * v₃ + u₃ * v₁ + u₃ * v₂)

def vecScale (a : F) (v : V) : V :=
  (a * v.1, a * v.2.1, a * v.2.2.1, a * v.2.2.2)

def quadScale (a : F) (w : W) : W :=
  (a * w.1, a * w.2)

def modelMul {split : Bool} (x y : Model split) : Model split :=
  let x : F × V × W := x
  let y : F × V × W := y
  let a := x.1
  let u := x.2.1
  let w := x.2.2
  let b := y.1
  let v := y.2.1
  let z := y.2.2
  (a * b, vecScale a v + vecScale b u, quadScale a z + quadScale b w + pairing split u v)

instance (split : Bool) : Mul (Model split) := ⟨modelMul⟩
instance (split : Bool) : One (Model split) := ⟨(1, 0, 0)⟩

instance (split : Bool) : CommRing (Model split) := by
  apply CommRing.ofMinimalAxioms add_assoc zero_add neg_add_cancel
  · intro x y z
    change (modelMul (modelMul x y) z : F × V × W) = modelMul x (modelMul y z)
    rcases x with ⟨a, ⟨u₀, u₁, u₂, u₃⟩, w₀, w₁⟩
    rcases y with ⟨b, ⟨v₀, v₁, v₂, v₃⟩, z₀, z₁⟩
    rcases z with ⟨c, ⟨p₀, p₁, p₂, p₃⟩, q₀, q₁⟩
    cases split <;> repeat' apply Prod.ext <;>
      simp [modelMul, pairing, vecScale, quadScale] <;> ring_nf <;> simp
  · intro x y
    change (modelMul x y : F × V × W) = modelMul y x
    rcases x with ⟨a, ⟨u₀, u₁, u₂, u₃⟩, w₀, w₁⟩
    rcases y with ⟨b, ⟨v₀, v₁, v₂, v₃⟩, z₀, z₁⟩
    cases split <;> repeat' apply Prod.ext <;>
      simp [modelMul, pairing, vecScale, quadScale] <;> ring_nf <;> simp
  · intro x
    change (modelMul (split := split) (1, 0, 0) x : F × V × W) = x
    rcases x with ⟨a, ⟨u₀, u₁, u₂, u₃⟩, w₀, w₁⟩
    cases split <;> repeat' apply Prod.ext <;>
      simp [modelMul, pairing, vecScale, quadScale]
  · intro x y z
    change (modelMul x (y + z) : F × V × W) =
      (modelMul x y : F × V × W) + modelMul x z
    rcases x with ⟨a, ⟨u₀, u₁, u₂, u₃⟩, w₀, w₁⟩
    rcases y with ⟨b, ⟨v₀, v₁, v₂, v₃⟩, z₀, z₁⟩
    rcases z with ⟨c, ⟨p₀, p₁, p₂, p₃⟩, q₀, q₁⟩
    let x : Model split := (a, (u₀, u₁, u₂, u₃), w₀, w₁)
    let xy : F × V × W := modelMul x (b, (v₀, v₁, v₂, v₃), z₀, z₁)
    let xz : F × V × W := modelMul x (c, (p₀, p₁, p₂, p₃), q₀, q₁)
    change (modelMul x (b + c, (v₀ + p₀, v₁ + p₁, v₂ + p₂, v₃ + p₃), z₀ + q₀, z₁ + q₁) :
        F × V × W) =
      (xy.1 + xz.1, xy.2.1 + xz.2.1, xy.2.2 + xz.2.2)
    cases split <;> repeat' apply Prod.ext <;>
      simp [x, xy, xz, modelMul, pairing, vecScale, quadScale] <;> ring_nf <;> simp

attribute [-instance] instAddCommGroupModel

theorem pairing_surjective {split : Bool} (u : V) (hu : u ≠ 0) :
    Function.Surjective (pairing split u) := by
  cases split
  · exact (by decide : ∀ v : V, v ≠ 0 → ∀ w : W, ∃ v' : V, pairing false v v' = w) u hu
  · exact (by decide : ∀ v : V, v ≠ 0 → ∀ w : W, ∃ v' : V, pairing true v v' = w) u hu

def scalar {split : Bool} (x : Model split) : F := (x : F × V × W).1
def linear {split : Bool} (x : Model split) : V := (x : F × V × W).2.1
def quadratic {split : Bool} (x : Model split) : W := (x : F × V × W).2.2

def relabel (split : Bool) {original : Bool} (x : Model original) : Model split :=
  (x : F × V × W)

def liftQuad (split : Bool) (w : W) : Model split := (0, 0, w)

private theorem scalar_cases (a : F) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : F, a = 0 ∨ a = 1) a

set_option maxRecDepth 4096 in
private theorem fourthPower {split : Bool} (x : Model split) (h : scalar x = 1) :
    x * x * (x * x) = 1 := by
  cases split
  · exact (by decide : ∀ x : Model false, scalar x = 1 → x * x * (x * x) = 1) x h
  · exact (by decide : ∀ x : Model true, scalar x = 1 → x * x * (x * x) = 1) x h

private theorem scalar_unit {split : Bool} (x : Model split) (h : scalar x = 1) :
    IsUnit x := by
  have hr : x * (x * (x * x)) = 1 := by rw [← mul_assoc, fourthPower x h]
  exact ⟨⟨x, x * (x * x), hr, by simpa [mul_comm] using hr⟩, rfl⟩

private theorem vecScale_zero (u : V) : vecScale 0 u = 0 := by
  repeat' apply Prod.ext <;> simp [vecScale]

private theorem vecScale_zero_right (a : F) : vecScale a 0 = 0 := by
  repeat' apply Prod.ext <;> simp [vecScale]

private theorem quadScale_zero (w : W) : quadScale 0 w = 0 := by
  repeat' apply Prod.ext <;> simp [quadScale]

private theorem vecScale_one (u : V) : vecScale 1 u = u := by
  repeat' apply Prod.ext <;> simp [vecScale]

private theorem quadScale_one (w : W) : quadScale 1 w = w := by
  repeat' apply Prod.ext <;> simp [quadScale]

private theorem pairing_zero_right (split : Bool) (v : V) : pairing split v 0 = 0 := by
  rcases v with ⟨v₀, v₁, v₂, v₃⟩
  cases split <;> apply Prod.ext <;> simp [pairing]

private theorem product_radical_zero {split : Bool} (u v : V) (w z : W) :
    modelMul (split := split) (0, u, w) (0, v, z) = liftQuad split (pairing split u v) := by
  change (modelMul (split := split) (0, u, w) (0, v, z) : F × V × W) =
    (0, 0, pairing split u v)
  simp [modelMul, vecScale_zero, quadScale_zero]
  rfl

private theorem product_radical_one {split : Bool} (u v : V) (w z : W) :
    modelMul (split := split) (1, u, w) (0, v, z) =
      (show Model split from (0, v, z)) + liftQuad split (pairing split u v) := by
  change (modelMul (split := split) (1, u, w) (0, v, z) : F × V × W) =
    ((0 : F) + 0, v + 0, z + pairing split u v)
  simp [modelMul, vecScale_zero, vecScale_one, quadScale_zero, quadScale_one]
  rfl

private theorem pairing_comm (split : Bool) (u v : V) : pairing split u v = pairing split v u := by
  rcases u with ⟨u₀, u₁, u₂, u₃⟩
  rcases v with ⟨v₀, v₁, v₂, v₃⟩
  cases split <;> apply Prod.ext <;> simp [pairing] <;> ring

private theorem quad_mem {split : Bool} (I : Ideal (Model split))
    {v : V} {w : W} (hv : v ≠ 0) (h : (show Model split from (0, v, w)) ∈ I)
    (z : W) : liftQuad split z ∈ I := by
  obtain ⟨u, hu⟩ := pairing_surjective (split := split) v hv z
  have hm := I.mul_mem_left (show Model split from (0, u, 0)) h
  change modelMul (split := split) (0, u, 0) (0, v, w) ∈ I at hm
  rwa [product_radical_zero, pairing_comm split u v, hu] at hm

private theorem transfer_mul {source dest : Bool} (I : Ideal (Model source))
    {x : Model dest} (hx : relabel source x ∈ I) (r : Model dest) :
    relabel source (r * x) ∈ I := by
  rcases x with ⟨a, v, w⟩
  rcases r with ⟨b, u, z⟩
  change (show Model source from (a, v, w)) ∈ I at hx
  change relabel source (modelMul (split := dest) (b, u, z) (a, v, w)) ∈ I
  rcases scalar_cases a with rfl | rfl
  · have hquad : liftQuad source (pairing dest u v) ∈ I := by
      by_cases hv : v = 0
      · subst v
        rw [pairing_zero_right]
        exact I.zero_mem
      · exact quad_mem I hv hx _
    rcases scalar_cases b with rfl | rfl
    · rw [product_radical_zero]
      exact hquad
    · rw [product_radical_one]
      exact I.add_mem hx hquad
  · have htop := I.eq_top_of_isUnit_mem hx
        (scalar_unit (show Model source from (1, v, w)) rfl)
    rw [htop]
    exact Submodule.mem_top

def transferIdeal {source : Bool} (dest : Bool) (I : Ideal (Model source)) : Ideal (Model dest) where
  carrier := {x | relabel source x ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' := fun r _ h => transfer_mul I h r

def orderIso : Ideal (Model false) ≃o Ideal (Model true) where
  toFun := transferIdeal true
  invFun := transferIdeal false
  left_inv I := by ext x; rfl
  right_inv I := by ext x; rfl
  map_rel_iff' := Iff.rfl

end IdealZeroProduct

namespace IdealZeroProduct

def plusGenerator {A : Type} [Add A] [DecidableEq A] (a : A) (s : Finset A) : Finset A :=
  s ∪ s.image (a + ·)

def sums {A : Type} [Add A] [Zero A] [DecidableEq A] : List A → Finset A
  | [] => {0}
  | a :: rest => plusGenerator a (sums rest)

def spans {A : Type} [Add A] [Zero A] [DecidableEq A] : List A → Finset (Finset A)
  | [] => {{0}}
  | a :: rest =>
      let previous := spans rest
      previous ∪ previous.image (plusGenerator a)

theorem zero_mem_sums {A : Type} [Add A] [Zero A] [DecidableEq A] (xs : List A) :
    0 ∈ sums xs := by
  induction xs with
  | nil => simp [sums]
  | cons a rest ih => exact Finset.mem_union_left _ ih

theorem mem_sums_of_mem {A : Type} [AddZeroClass A] [DecidableEq A]
    {xs : List A} {x : A} (hx : x ∈ xs) : x ∈ sums xs := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
      rcases List.mem_cons.mp hx with rfl | hr
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, zero_mem_sums _, ?_⟩)
        exact add_zero _
      · exact Finset.mem_union_left _ (ih hr)

theorem sums_mem_of_all_mem {A : Type} [AddGroup A] [DecidableEq A] (G : AddSubgroup A)
    (xs : List A) (hxs : ∀ x ∈ xs, x ∈ G)
    {x : A} (hx : x ∈ sums xs) : x ∈ G := by
  induction xs generalizing x with
  | nil =>
      have heq : x = 0 := Finset.mem_singleton.mp hx
      rw [heq]
      exact G.zero_mem
  | cons a rest ih =>
      have hr : ∀ b ∈ rest, b ∈ G := fun b hb => hxs b (List.mem_cons_of_mem _ hb)
      rcases Finset.mem_union.mp hx with h | h
      · exact ih hr h
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        exact G.add_mem (hxs a (List.mem_cons_self)) (ih hr hb)

theorem sums_filter_mem_spans {A : Type} [Add A] [Zero A] [DecidableEq A]
    (p : A → Bool) (xs : List A) : sums (xs.filter p) ∈ spans xs := by
  induction xs with
  | nil => simp [sums, spans]
  | cons a rest ih =>
      cases hp : p a with
      | false =>
          simp [List.filter_cons, hp, spans, ih]
      | true =>
          simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, if_true, sums, spans]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ih, rfl⟩)

def additive {A : Type} [Add A] [Zero A] [DecidableEq A] (s : Finset A) : Prop :=
  0 ∈ s ∧ ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s

instance {A : Type} [Add A] [Zero A] [DecidableEq A] (s : Finset A) :
    Decidable (additive s) := by
  unfold additive
  infer_instance

def subspaces {A : Type} [Add A] [Zero A] [DecidableEq A] (xs : List A) :
    Finset (Finset A) := (spans xs).filter additive

theorem represent_subgroup {A : Type} [AddGroup A] [DecidableEq A] (xs : List A)
    (cover : ∀ x, x ∈ xs) (G : AddSubgroup A) :
    ∃ s ∈ subspaces xs, ∀ x, x ∈ s ↔ x ∈ G := by
  classical
  let p : A → Bool := fun x => decide (x ∈ G)
  let ys := xs.filter p
  have hy : ∀ x, x ∈ ys ↔ x ∈ G := by
    intro x
    change x ∈ xs.filter p ↔ x ∈ G
    simp [List.mem_filter, cover x, p]
  have hm : ∀ x, x ∈ sums ys ↔ x ∈ G :=
    fun x => ⟨sums_mem_of_all_mem G ys (fun y hy' => (hy y).mp hy'),
      fun hx => mem_sums_of_mem ((hy x).mpr hx)⟩
  refine ⟨sums ys, Finset.mem_filter.mpr ⟨sums_filter_mem_spans p xs, ?_⟩, hm⟩
  exact ⟨(hm 0).mpr G.zero_mem,
    fun x hx y hy' => (hm _).mpr (G.add_mem ((hm x).mp hx) ((hm y).mp hy'))⟩

def grid {A B : Type} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem grid_complete {A B : Type} {xs : List A} {ys : List B}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) (u : A × B) : u ∈ grid xs ys := by
  rcases u with ⟨x, y⟩
  simp only [grid, List.mem_flatMap, List.mem_map]
  exact ⟨x, hx x, y, hy y, rfl⟩

def bitList : List (ZMod 2) := [0, 1]
theorem bitList_complete : ∀ x, x ∈ bitList := by decide

def twoBits := grid bitList bitList
def fourBits := grid bitList (grid bitList twoBits)

theorem twoBits_complete : ∀ x, x ∈ twoBits :=
  grid_complete bitList_complete bitList_complete

theorem fourBits_complete : ∀ x, x ∈ fourBits :=
  grid_complete bitList_complete (grid_complete bitList_complete twoBits_complete)

end IdealZeroProduct

namespace IdealZeroProduct

def liftLin (split : Bool) (u : V) : Model split := (0, u, 0)

def quadHom (split : Bool) : W →+ Model split where
  toFun := liftQuad split
  map_zero' := rfl
  map_add' _ _ := rfl

def linHom (split : Bool) : V →+ Model split where
  toFun := liftLin split
  map_zero' := rfl
  map_add' _ _ := rfl

def smallRow (split : Bool) (s : Finset W) : Finset (Model split) :=
  s.image (liftQuad split)

def liftRadical (split : Bool) (p : V × W) : Model split := (0, p.1, p.2)

def largeRow (split : Bool) (s : Finset V) : Finset (Model split) :=
  (s ×ˢ (Finset.univ : Finset W)).image (liftRadical split)

def classifyRows (split : Bool) : Finset (Finset (Model split)) :=
  insert Finset.univ ((subspaces twoBits).image (smallRow split) ∪
    (subspaces fourBits).image (largeRow split))

theorem mem_smallRow (split : Bool) (s : Finset W) (a : F) (v : V) (w : W) :
    (show Model split from (a, v, w)) ∈ smallRow split s ↔ a = 0 ∧ v = 0 ∧ w ∈ s := by
  rw [smallRow, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    change (0, 0, u) = (a, v, w) at heq
    cases heq
    exact ⟨rfl, rfl, hu⟩
  · rintro ⟨rfl, rfl, hw⟩
    exact ⟨w, hw, rfl⟩

theorem mem_largeRow (split : Bool) (s : Finset V) (a : F) (v : V) (w : W) :
    (show Model split from (a, v, w)) ∈ largeRow split s ↔ a = 0 ∧ v ∈ s := by
  rw [largeRow, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, z⟩, hu, heq⟩
    change (0, u, z) = (a, v, w) at heq
    cases heq
    exact ⟨rfl, (Finset.mem_product.mp hu).1⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨(v, w), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩

def smallIdeal (split : Bool) (s : Finset W) (hs : additive s) : Ideal (Model split) where
  carrier := smallRow split s
  zero_mem' := (mem_smallRow split s 0 0 0).mpr ⟨rfl, rfl, hs.1⟩
  add_mem' := by
    rintro ⟨a, u, w⟩ ⟨b, v, z⟩ hx hy
    obtain ⟨rfl, rfl, hw⟩ := (mem_smallRow split s a u w).mp hx
    obtain ⟨rfl, rfl, hz⟩ := (mem_smallRow split s b v z).mp hy
    have heq : liftQuad split w + liftQuad split z = liftQuad split (w + z) :=
      (quadHom split).map_add w z |>.symm
    change liftQuad split w + liftQuad split z ∈ smallRow split s
    rw [heq]
    exact (mem_smallRow split s 0 0 _).mpr ⟨rfl, rfl, hs.2 w hw z hz⟩
  smul_mem' := by
    rintro ⟨b, v, z⟩ ⟨a, u, w⟩ hx
    obtain ⟨rfl, rfl, hw⟩ := (mem_smallRow split s a u w).mp hx
    change modelMul (split := split) (b, v, z) (0, 0, w) ∈ smallRow split s
    rcases scalar_cases b with rfl | rfl
    · rw [product_radical_zero, pairing_zero_right]
      exact (mem_smallRow split s 0 0 0).mpr ⟨rfl, rfl, hs.1⟩
    · rw [product_radical_one, pairing_zero_right]
      change liftQuad split w + (0 : Model split) ∈ smallRow split s
      rw [add_zero]
      exact (mem_smallRow split s 0 0 w).mpr ⟨rfl, rfl, hw⟩

def largeIdeal (split : Bool) (s : Finset V) (hs : additive s) : Ideal (Model split) where
  carrier := largeRow split s
  zero_mem' := (mem_largeRow split s 0 0 0).mpr ⟨rfl, hs.1⟩
  add_mem' := by
    rintro ⟨a, u, w⟩ ⟨b, v, z⟩ hx hy
    obtain ⟨rfl, hu⟩ := (mem_largeRow split s a u w).mp hx
    obtain ⟨rfl, hv⟩ := (mem_largeRow split s b v z).mp hy
    have heq : (show Model split from (0, u, w)) + (show Model split from (0, v, z)) = (0, u + v, w + z) := by
      change (show F × V × W from (0, u, w)) + (0, v, z) = (0, u + v, w + z)
      change ((0 : F) + 0, u + v, w + z) = (0, u + v, w + z)
      rw [zero_add]
    change (show Model split from (0, u, w)) + (show Model split from (0, v, z)) ∈ largeRow split s
    rw [heq]
    exact (mem_largeRow split s 0 _ _).mpr ⟨rfl, hs.2 u hu v hv⟩
  smul_mem' := by
    rintro ⟨b, v, z⟩ ⟨a, u, w⟩ hx
    obtain ⟨rfl, hu⟩ := (mem_largeRow split s a u w).mp hx
    change modelMul (split := split) (b, v, z) (0, u, w) ∈ largeRow split s
    rcases scalar_cases b with rfl | rfl
    · rw [product_radical_zero]
      exact (mem_largeRow split s 0 0 _).mpr ⟨rfl, hs.1⟩
    · rw [product_radical_one]
      have heq : (show Model split from (0, u, w)) + liftQuad split (pairing split v u) =
          (0, u, w + pairing split v u) := by
        change ((0 : F) + 0, u + 0, w + pairing split v u) =
          (0, u, w + pairing split v u)
        rw [zero_add, add_zero]
      rw [heq]
      exact (mem_largeRow split s 0 u _).mpr ⟨rfl, hu⟩

theorem classifyRows_sound (split : Bool) {s : Finset (Model split)}
    (hs : s ∈ classifyRows split) : ∃ I : Ideal (Model split), ∀ x, x ∈ s ↔ x ∈ I := by
  rw [classifyRows, Finset.mem_insert, Finset.mem_union] at hs
  rcases hs with rfl | hs | hs
  · exact ⟨⊤, fun x => by simp⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨smallIdeal split t (Finset.mem_filter.mp ht).2, fun _ => Iff.rfl⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨largeIdeal split t (Finset.mem_filter.mp ht).2, fun _ => Iff.rfl⟩

def idealPreimage {A : Type} [AddGroup A] {split : Bool}
    (I : Ideal (Model split)) (f : A →+ Model split) : AddSubgroup A where
  carrier := {x | f x ∈ I}
  zero_mem' := by change f 0 ∈ I; rw [map_zero]; exact I.zero_mem
  add_mem' := fun {x y} hx hy => by
    change f (x + y) ∈ I
    rw [map_add]
    exact I.add_mem hx hy
  neg_mem' := fun {x} hx => by
    change f (-x) ∈ I
    rw [map_neg]
    simpa only [zero_sub] using I.sub_mem I.zero_mem (show f x ∈ I from hx)

theorem classifyRows_complete (split : Bool) (I : Ideal (Model split)) :
    ∃ s ∈ classifyRows split, ∀ x, x ∈ s ↔ x ∈ I := by
  classical
  by_cases htop : I = ⊤
  · subst I
    exact ⟨Finset.univ, Finset.mem_insert_self _ _, fun x => by simp⟩
  have hscalar {x : Model split} (hx : x ∈ I) : scalar x = 0 := by
    rcases scalar_cases (scalar x) with h | h
    · exact h
    · exact False.elim (htop (I.eq_top_of_isUnit_mem hx (scalar_unit x h)))
  by_cases hwide : ∃ x ∈ I, linear x ≠ 0
  · obtain ⟨⟨a, v, w⟩, hmem, hv⟩ := hwide
    have ha := hscalar hmem
    change a = 0 at ha
    subst a
    have hquad (z : W) : liftQuad split z ∈ I := quad_mem I hv hmem z
    let G := idealPreimage I (linHom split)
    obtain ⟨s, hs, hG⟩ := represent_subgroup fourBits fourBits_complete G
    refine ⟨largeRow split s, Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)), ?_⟩
    rintro ⟨b, u, z⟩
    rw [mem_largeRow]
    constructor
    · rintro ⟨rfl, hu⟩
      have hlin : liftLin split u ∈ I := (hG u).mp hu
      have hadd := I.add_mem hlin (hquad z)
      have heq : liftLin split u + liftQuad split z = (0, u, z) := by
        change ((0 : F) + 0, u + 0, 0 + z) = (0, u, z)
        rw [zero_add, add_zero, zero_add]
      rwa [heq] at hadd
    · intro hx
      have hb := hscalar hx
      change b = 0 at hb
      refine ⟨hb, (hG u).mpr ?_⟩
      subst b
      have hsub := I.sub_mem hx (hquad z)
      have heq : (show Model split from (0, u, z)) - liftQuad split z = liftLin split u := by
        change (show Model split from (0, u, z)) - (quadHom split) z = (0, u, 0)
        rw [sub_eq_add_neg, ← map_neg]
        change ((0 : F) + 0, u + 0, z + -z) = (0, u, 0)
        rw [zero_add, add_zero, add_neg_cancel]
      rwa [heq] at hsub
  · let G := idealPreimage I (quadHom split)
    obtain ⟨s, hs, hG⟩ := represent_subgroup twoBits twoBits_complete G
    refine ⟨smallRow split s, Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)), ?_⟩
    rintro ⟨b, u, z⟩
    rw [mem_smallRow]
    constructor
    · rintro ⟨rfl, rfl, hz⟩
      exact (hG z).mp hz
    · intro hx
      have hb := hscalar hx
      change b = 0 at hb
      have hu : u = 0 := by
        by_contra hn
        exact hwide ⟨(b, u, z), hx, hn⟩
      subst b
      subst u
      exact ⟨rfl, rfl, (hG z).mpr hx⟩

end IdealZeroProduct

namespace IdealZeroProduct

variable {R : Type} [CommRing R] [DecidableEq R]

noncomputable def labelIdeal (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (s : ↥(c)) : Ideal R :=
  (sound s s.2).choose

theorem labelIdeal_spec (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (s : ↥(c)) (x : R) :
    x ∈ s.1 ↔ x ∈ labelIdeal c sound s :=
  (sound s s.2).choose_spec x

noncomputable def labelEquiv (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (complete : ∀ I : Ideal R, ∃ s ∈ c, ∀ x, x ∈ s ↔ x ∈ I) :
    ↥(c) ≃ Ideal R :=
  Equiv.ofBijective (labelIdeal c sound) ⟨by
    intro s t h
    apply Subtype.ext
    ext x
    exact (labelIdeal_spec c sound s x).trans (h ▸ (labelIdeal_spec c sound t x).symm), by
    intro I
    obtain ⟨s, hs, hI⟩ := complete I
    refine ⟨⟨s, hs⟩, ?_⟩
    ext x
    exact (labelIdeal_spec c sound ⟨s, hs⟩ x).symm.trans (hI x)⟩

def zeroRows (s t : Finset R) : Prop := ∀ a ∈ s, ∀ b ∈ t, a * b = 0

instance (s t : Finset R) : Decidable (zeroRows s t) := by
  unfold zeroRows
  infer_instance

def zeroPairs (c : Finset (Finset R)) : Finset (Finset R × Finset R) :=
  ((c) ×ˢ (c)).filter fun p => zeroRows p.1 p.2

theorem zeroRows_iff (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (s t : ↥(c)) :
    zeroRows s.1 t.1 ↔ labelIdeal c sound s * labelIdeal c sound t = ⊥ := by
  rw [← le_bot_iff, Ideal.mul_le]
  constructor
  · intro h a ha b hb
    exact Ideal.mem_bot.mpr
      (h a ((labelIdeal_spec c sound s a).mpr ha) b ((labelIdeal_spec c sound t b).mpr hb))
  · intro h a ha b hb
    exact Ideal.mem_bot.mp
      (h a ((labelIdeal_spec c sound s a).mp ha) b ((labelIdeal_spec c sound t b).mp hb))

theorem ideal_card (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (complete : ∀ I : Ideal R, ∃ s ∈ c, ∀ x, x ∈ s ↔ x ∈ I) :
    Nat.card (Ideal R) = (c).card := by
  rw [Nat.card_congr (labelEquiv c sound complete).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

noncomputable def zeroPairEquiv (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (complete : ∀ I : Ideal R, ∃ s ∈ c, ∀ x, x ∈ s ↔ x ∈ I) :
    ↥(zeroPairs c) ≃ {I : Fin 2 → Ideal R // ∏ i, I i = ⊥} := by
  let carrier := (c) ×ˢ (c)
  let e : ↥carrier ≃ (Fin 2 → Ideal R) :=
    (Equiv.Finset.prod _ _).trans
      (((labelEquiv c sound complete).prodCongr (labelEquiv c sound complete)).trans
        (finTwoArrowEquiv (Ideal R)).symm)
  let embedded : ↥(zeroPairs c) ≃ {p : ↥carrier // zeroRows p.1.1 p.1.2} :=
    { toFun := fun p => ⟨⟨p.1, (Finset.mem_filter.mp p.2).1⟩, (Finset.mem_filter.mp p.2).2⟩
      invFun := fun p => ⟨p.1.1, Finset.mem_filter.mpr ⟨p.1.2, p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine embedded.trans (e.subtypeEquiv fun p => ?_)
  rw [Fin.prod_univ_two]
  exact zeroRows_iff c sound
    ⟨p.1.1, (Finset.mem_product.mp p.2).1⟩ ⟨p.1.2, (Finset.mem_product.mp p.2).2⟩

theorem zero_pair_card (c : Finset (Finset R))
    (sound : ∀ s ∈ c, ∃ I : Ideal R, ∀ x, x ∈ s ↔ x ∈ I) (complete : ∀ I : Ideal R, ∃ s ∈ c, ∀ x, x ∈ s ↔ x ∈ I) :
    Nat.card {I : Fin 2 → Ideal R // ∏ i, I i = ⊥} = (zeroPairs c).card := by
  rw [Nat.card_congr (zeroPairEquiv c sound complete).symm, Nat.card_eq_fintype_card, Fintype.card_coe]


end IdealZeroProduct
namespace IdealZeroProduct

def quadSpans0 : Finset (Finset W) := {{0}}

theorem quadSpans0_eq : spans ([] : List W) = quadSpans0 := rfl

def quadSpans1 : Finset (Finset W) := {
  {(0, 0)},
  {(0, 0), (1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem quadSpans1_eq : spans ([(1, 1)] : List W) = quadSpans1 := by
  change spans ([] : List W) ∪
    (spans ([] : List W)).image (plusGenerator (1, 1)) = quadSpans1
  rw [quadSpans0_eq]
  decide

def quadSpans2 : Finset (Finset W) := {
  {(0, 0)},
  {(0, 0), (1, 0)},
  {(0, 0), (1, 1)},
  {(0, 0), (1, 0), (0, 1), (1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem quadSpans2_eq : spans ([(1, 0), (1, 1)] : List W) = quadSpans2 := by
  change spans ([(1, 1)] : List W) ∪
    (spans ([(1, 1)] : List W)).image (plusGenerator (1, 0)) = quadSpans2
  rw [quadSpans1_eq]
  decide

def quadSpans3 : Finset (Finset W) := {
  {(0, 0)},
  {(0, 0), (1, 0)},
  {(0, 0), (0, 1)},
  {(0, 0), (1, 1)},
  {(0, 0), (1, 0), (0, 1), (1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem quadSpans3_eq : spans ([(0, 1), (1, 0), (1, 1)] : List W) = quadSpans3 := by
  change spans ([(1, 0), (1, 1)] : List W) ∪
    (spans ([(1, 0), (1, 1)] : List W)).image (plusGenerator (0, 1)) = quadSpans3
  rw [quadSpans2_eq]
  decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem quadSpans4_eq : spans ([(0, 0), (0, 1), (1, 0), (1, 1)] : List W) = quadSpans3 := by
  change spans ([(0, 1), (1, 0), (1, 1)] : List W) ∪
    (spans ([(0, 1), (1, 0), (1, 1)] : List W)).image (plusGenerator (0, 0)) = quadSpans3
  rw [quadSpans3_eq]
  decide

theorem quadSubspaces : subspaces twoBits = quadSpans3 := by
  change (spans ([(0, 0), (0, 1), (1, 0), (1, 1)] : List W)).filter additive = quadSpans3
  rw [quadSpans4_eq]
  decide

def linSpans0 : Finset (Finset V) := {{0}}

theorem linSpans0_eq : spans ([] : List V) = linSpans0 := rfl

def linSpans1 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans1_eq : spans ([(1, 1, 1, 1)] : List V) = linSpans1 := by
  change spans ([] : List V) ∪
    (spans ([] : List V)).image (plusGenerator (1, 1, 1, 1)) = linSpans1
  rw [linSpans0_eq]
  decide

def linSpans2 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans2_eq : spans ([(1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans2 := by
  change spans ([(1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 1, 1, 1)] : List V)).image (plusGenerator (1, 1, 1, 0)) = linSpans2
  rw [linSpans1_eq]
  decide

def linSpans3 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans3_eq : spans ([(1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans3 := by
  change spans ([(1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 1, 0, 1)) = linSpans3
  rw [linSpans2_eq]
  decide

def linSpans4 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans4_eq : spans ([(1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans4 := by
  change spans ([(1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 1, 0, 0)) = linSpans4
  rw [linSpans3_eq]
  decide

def linSpans5 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans5_eq : spans ([(1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans5 := by
  change spans ([(1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 0, 1, 1)) = linSpans5
  rw [linSpans4_eq]
  decide

def linSpans6 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans6_eq : spans ([(1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans6 := by
  change spans ([(1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 0, 1, 0)) = linSpans6
  rw [linSpans5_eq]
  decide

def linSpans7 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans7_eq : spans ([(1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans7 := by
  change spans ([(1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 0, 0, 1)) = linSpans7
  rw [linSpans6_eq]
  decide

def linSpans8 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans8_eq : spans ([(1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans8 := by
  change spans ([(1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (1, 0, 0, 0)) = linSpans8
  rw [linSpans7_eq]
  decide

def linSpans9 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans9_eq : spans ([(0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans9 := by
  change spans ([(1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 1, 1, 1)) = linSpans9
  rw [linSpans8_eq]
  decide

def linSpans10 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans10_eq : spans ([(0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans10 := by
  change spans ([(0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 1, 1, 0)) = linSpans10
  rw [linSpans9_eq]
  decide

def linSpans11 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans11_eq : spans ([(0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans11 := by
  change spans ([(0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 1, 0, 1)) = linSpans11
  rw [linSpans10_eq]
  decide

def linSpans12 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans12_eq : spans ([(0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans12 := by
  change spans ([(0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 1, 0, 0)) = linSpans12
  rw [linSpans11_eq]
  decide

def linSpans13 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans13_eq : spans ([(0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans13 := by
  change spans ([(0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 0, 1, 1)) = linSpans13
  rw [linSpans12_eq]
  decide

def linSpans14 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (0, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans14_eq : spans ([(0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans14 := by
  change spans ([(0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 0, 1, 0)) = linSpans14
  rw [linSpans13_eq]
  decide

def linSpans15 : Finset (Finset V) := {
  {(0, 0, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (0, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
  {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans15_eq : spans ([(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans15 := by
  change spans ([(0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 0, 0, 1)) = linSpans15
  rw [linSpans14_eq]
  decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem linSpans16_eq : spans ([(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) = linSpans15 := by
  change spans ([(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V) ∪
    (spans ([(0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).image (plusGenerator (0, 0, 0, 0)) = linSpans15
  rw [linSpans15_eq]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem linSubspaces : subspaces fourBits = linSpans15 := by
  change (spans ([(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1)] : List V)).filter additive = linSpans15
  rw [linSpans16_eq]
  decide

end IdealZeroProduct

namespace IdealZeroProduct

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fieldIdealCountChunked : (classifyRows false).card = 72 := by
  unfold classifyRows
  rw [quadSubspaces, linSubspaces]
  decide

end IdealZeroProduct



namespace IdealZeroProduct

open scoped BigOperators


private def row_top (split : Bool) : Finset (Model split) := Finset.univ

private def row_quad0 (split : Bool) : Finset (Model split) := smallRow split {(0, 0)}

private def row_quad1 (split : Bool) : Finset (Model split) := smallRow split {(0, 0), (1, 0)}

private def row_quad2 (split : Bool) : Finset (Model split) := smallRow split {(0, 0), (0, 1)}

private def row_quad3 (split : Bool) : Finset (Model split) := smallRow split {(0, 0), (1, 1)}

private def row_quad4 (split : Bool) : Finset (Model split) := smallRow split {(0, 0), (1, 0), (0, 1), (1, 1)}

private def row_lin1 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0)}

private def row_lin2 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0)}

private def row_lin3 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0)}

private def row_lin4 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 0)}

private def row_lin5 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 0)}

private def row_lin6 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 0)}

private def row_lin7 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 0)}

private def row_lin8 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 0, 1)}

private def row_lin9 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 1)}

private def row_lin10 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 1)}

private def row_lin11 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 1)}

private def row_lin12 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 1)}

private def row_lin13 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 1)}

private def row_lin14 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 1)}

private def row_lin15 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 1)}

private def row_lin16 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)}

private def row_lin17 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)}

private def row_lin18 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)}

private def row_lin19 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)}

private def row_lin20 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)}

private def row_lin21 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)}

private def row_lin22 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)}

private def row_lin23 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)}

private def row_lin24 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)}

private def row_lin25 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)}

private def row_lin26 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)}

private def row_lin27 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin28 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin29 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)}

private def row_lin30 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)}

private def row_lin31 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)}

private def row_lin32 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)}

private def row_lin33 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin34 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin35 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)}

private def row_lin36 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)}

private def row_lin37 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)}

private def row_lin38 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)}

private def row_lin39 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)}

private def row_lin40 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)}

private def row_lin41 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)}

private def row_lin42 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)}

private def row_lin43 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)}

private def row_lin44 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)}

private def row_lin45 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)}

private def row_lin46 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)}

private def row_lin47 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)}

private def row_lin48 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)}

private def row_lin49 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)}

private def row_lin50 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)}

private def row_lin51 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)}

private def row_lin52 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)}

private def row_lin53 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def row_lin54 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)}

private def row_lin55 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def row_lin56 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def row_lin57 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)}

private def row_lin58 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin59 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin60 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin61 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin62 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin63 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin64 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)}

private def row_lin65 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}

private def row_lin66 (split : Bool) : Finset (Model split) := largeRow split {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def rowList (split : Bool) : List (Finset (Model split)) := [
    row_top split,
    row_quad0 split,
    row_quad1 split,
    row_quad2 split,
    row_quad3 split,
    row_quad4 split,
    row_lin1 split,
    row_lin2 split,
    row_lin3 split,
    row_lin4 split,
    row_lin5 split,
    row_lin6 split,
    row_lin7 split,
    row_lin8 split,
    row_lin9 split,
    row_lin10 split,
    row_lin11 split,
    row_lin12 split,
    row_lin13 split,
    row_lin14 split,
    row_lin15 split,
    row_lin16 split,
    row_lin17 split,
    row_lin18 split,
    row_lin19 split,
    row_lin20 split,
    row_lin21 split,
    row_lin22 split,
    row_lin23 split,
    row_lin24 split,
    row_lin25 split,
    row_lin26 split,
    row_lin27 split,
    row_lin28 split,
    row_lin29 split,
    row_lin30 split,
    row_lin31 split,
    row_lin32 split,
    row_lin33 split,
    row_lin34 split,
    row_lin35 split,
    row_lin36 split,
    row_lin37 split,
    row_lin38 split,
    row_lin39 split,
    row_lin40 split,
    row_lin41 split,
    row_lin42 split,
    row_lin43 split,
    row_lin44 split,
    row_lin45 split,
    row_lin46 split,
    row_lin47 split,
    row_lin48 split,
    row_lin49 split,
    row_lin50 split,
    row_lin51 split,
    row_lin52 split,
    row_lin53 split,
    row_lin54 split,
    row_lin55 split,
    row_lin56 split,
    row_lin57 split,
    row_lin58 split,
    row_lin59 split,
    row_lin60 split,
    row_lin61 split,
    row_lin62 split,
    row_lin63 split,
    row_lin64 split,
    row_lin65 split,
    row_lin66 split
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowList_nodup (split : Bool) : (rowList split).Nodup := by
  cases split <;> decide

private def rowFinset (split : Bool) : Finset (Finset (Model split)) :=
  ⟨(rowList split : Multiset (Finset (Model split))), rowList_nodup split⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFinset_eq (split : Bool) : classifyRows split = rowFinset split := by
  unfold classifyRows
  rw [quadSubspaces, linSubspaces]
  cases split <;> decide

private def rowCount {R : Type} [CommRing R] [DecidableEq R]
    (c : Finset (Finset R)) (s : Finset R) : Nat :=
  (c.filter (zeroRows s)).card

private theorem zero_pairs_row_sum {R : Type} [CommRing R] [DecidableEq R]
    (c : Finset (Finset R)) :
    (zeroPairs c).card = ∑ s ∈ c, rowCount c s := by
  rw [zeroPairs, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rowCount, Finset.card_filter]

private theorem rowFinset_sum (split : Bool) :
    ∑ s ∈ rowFinset split, rowCount (rowFinset split) s =
      ((rowList split).map (rowCount (rowFinset split))).sum := rfl



private inductive RowLabel where
  | top
  | quad (vectors : Finset W)
  | lin (vectors : Finset V)

private def RowLabel.elements (split : Bool) : RowLabel → Finset (Model split)
  | .top => Finset.univ
  | .quad s => smallRow split s
  | .lin s => largeRow split s

private def zeroByLabel (split : Bool) : RowLabel → RowLabel → Prop
  | .top, .top => False
  | .top, .quad s | .quad s, .top => ∀ w ∈ s, w = 0
  | .top, .lin s | .lin s, .top => s = ∅
  | .quad _, .quad _ | .quad _, .lin _ | .lin _, .quad _ => True
  | .lin s, .lin t => ∀ v ∈ s, ∀ u ∈ t, pairing split v u = 0

private instance (split : Bool) (a b : RowLabel) : Decidable (zeroByLabel split a b) := by
  cases a <;> cases b <;> unfold zeroByLabel <;> infer_instance

private theorem top_zero_iff {split : Bool} (s : Finset (Model split)) :
    zeroRows Finset.univ s ↔ ∀ y ∈ s, y = 0 := by
  constructor
  · intro h y hy
    simpa only [one_mul] using h 1 (Finset.mem_univ 1) y hy
  · intro h x _ y hy
    rw [h y hy, mul_zero]

private theorem zeroRows_comm {R : Type} [CommRing R] [DecidableEq R] (s t : Finset R) :
    zeroRows s t ↔ zeroRows t s := by
  exact ⟨fun h a ha b hb => by simpa only [mul_comm] using h b hb a ha,
    fun h a ha b hb => by simpa only [mul_comm] using h b hb a ha⟩

private theorem liftQuad_eq_zero {split : Bool} (w : W) : liftQuad split w = 0 ↔ w = 0 := by
  constructor
  · intro h
    exact congrArg quadratic h
  · rintro rfl
    rfl

private theorem pairing_zero_left (split : Bool) (v : V) : pairing split 0 v = 0 := by
  rw [pairing_comm, pairing_zero_right]

private theorem top_small_zero {split : Bool} (s : Finset W) :
    zeroRows Finset.univ (smallRow split s) ↔ ∀ w ∈ s, w = 0 := by
  rw [top_zero_iff]
  constructor
  · intro h w hw
    exact (liftQuad_eq_zero w).mp (h _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
  · intro h x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact (liftQuad_eq_zero w).mpr (h w hw)

private theorem top_large_zero {split : Bool} (s : Finset V) :
    zeroRows Finset.univ (largeRow split s) ↔ s = ∅ := by
  rw [top_zero_iff]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hm : (show Model split from (0, v, (1, 0))) ∈ largeRow split s :=
      (mem_largeRow split s 0 v (1, 0)).mpr ⟨rfl, hv⟩
    have bad : (1 : F) = 0 := congrArg (fun x => (quadratic x).1) (h _ hm)
    exact (by decide : (1 : F) ≠ 0) bad
  · rintro rfl ⟨a, v, w⟩ h
    exact False.elim (Finset.notMem_empty v ((mem_largeRow split ∅ a v w).mp h).2)

private theorem small_small_zero {split : Bool} (s t : Finset W) :
    zeroRows (smallRow split s) (smallRow split t) := by
  rintro ⟨a, v, w⟩ hx ⟨b, u, z⟩ hy
  obtain ⟨rfl, rfl, _⟩ := (mem_smallRow split s a v w).mp hx
  obtain ⟨rfl, rfl, _⟩ := (mem_smallRow split t b u z).mp hy
  change modelMul (split := split) (0, 0, w) (0, 0, z) = 0
  rw [product_radical_zero, pairing_zero_right]
  rfl

private theorem small_large_zero {split : Bool} (s : Finset W) (t : Finset V) :
    zeroRows (smallRow split s) (largeRow split t) := by
  rintro ⟨a, v, w⟩ hx ⟨b, u, z⟩ hy
  obtain ⟨rfl, rfl, _⟩ := (mem_smallRow split s a v w).mp hx
  obtain ⟨rfl, _⟩ := (mem_largeRow split t b u z).mp hy
  change modelMul (split := split) (0, 0, w) (0, u, z) = 0
  rw [product_radical_zero, pairing_zero_left]
  rfl

private theorem large_large_zero {split : Bool} (s t : Finset V) :
    zeroRows (largeRow split s) (largeRow split t) ↔
      ∀ v ∈ s, ∀ u ∈ t, pairing split v u = 0 := by
  constructor
  · intro h v hv u hu
    have hm := h (0, v, 0) ((mem_largeRow split s 0 v 0).mpr ⟨rfl, hv⟩) (0, u, 0)
      ((mem_largeRow split t 0 u 0).mpr ⟨rfl, hu⟩)
    change modelMul (split := split) (0, v, 0) (0, u, 0) = 0 at hm
    rw [product_radical_zero] at hm
    exact (liftQuad_eq_zero _).mp hm
  · intro h
    rintro ⟨a, v, w⟩ hx ⟨b, u, z⟩ hy
    obtain ⟨rfl, hv⟩ := (mem_largeRow split s a v w).mp hx
    obtain ⟨rfl, hu⟩ := (mem_largeRow split t b u z).mp hy
    change modelMul (split := split) (0, v, w) (0, u, z) = 0
    rw [product_radical_zero]
    exact (liftQuad_eq_zero _).mpr (h v hv u hu)

private theorem zeroByLabel_spec (split : Bool) (a b : RowLabel) :
    zeroByLabel split a b ↔ zeroRows (a.elements split) (b.elements split) := by
  cases a <;> cases b <;> unfold zeroByLabel RowLabel.elements
  · rw [top_zero_iff]
    exact ⟨False.elim, fun h => (by decide : (1 : F) ≠ 0)
      (congrArg scalar (h 1 (Finset.mem_univ 1)))⟩
  · exact (top_small_zero _).symm
  · exact (top_large_zero _).symm
  · exact (top_small_zero _).symm.trans (zeroRows_comm _ _)
  · exact iff_true_intro (small_small_zero _ _) |>.symm
  · exact iff_true_intro (small_large_zero _ _) |>.symm
  · exact (top_large_zero _).symm.trans (zeroRows_comm _ _)
  · exact iff_true_intro ((zeroRows_comm _ _).mp (small_large_zero _ _)) |>.symm
  · exact (large_large_zero _ _).symm

private def labelCount (split : Bool) (labels : List RowLabel) (r : RowLabel) : Nat :=
  (labels.filter fun t => decide (zeroByLabel split r t)).length

private theorem count_filter_map (split : Bool) (labels : List RowLabel) (r : RowLabel) :
    ((labels.map (RowLabel.elements split)).filter
      (fun t => decide (zeroRows (r.elements split) t))).length =
    labelCount split labels r := by
  induction labels with
  | nil => rfl
  | cons t ts ih =>
    have h : decide (zeroRows (r.elements split) (t.elements split)) =
        decide (zeroByLabel split r t) := by
      by_cases hz : zeroByLabel split r t
      · rw [decide_eq_true ((zeroByLabel_spec split r t).mp hz), decide_eq_true hz]
      · rw [decide_eq_false (mt (zeroByLabel_spec split r t).mpr hz), decide_eq_false hz]
    unfold labelCount at *
    cases he : decide (zeroByLabel split r t) <;> simp [h, he, ih]


private def label_top : RowLabel := RowLabel.top

private def label_quad0 : RowLabel := RowLabel.quad {(0, 0)}

private def label_quad1 : RowLabel := RowLabel.quad {(0, 0), (1, 0)}

private def label_quad2 : RowLabel := RowLabel.quad {(0, 0), (0, 1)}

private def label_quad3 : RowLabel := RowLabel.quad {(0, 0), (1, 1)}

private def label_quad4 : RowLabel := RowLabel.quad {(0, 0), (1, 0), (0, 1), (1, 1)}

private def label_lin1 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0)}

private def label_lin2 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0)}

private def label_lin3 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0)}

private def label_lin4 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 0)}

private def label_lin5 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 0)}

private def label_lin6 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 0)}

private def label_lin7 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 0)}

private def label_lin8 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 0, 1)}

private def label_lin9 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 1)}

private def label_lin10 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 1)}

private def label_lin11 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 1)}

private def label_lin12 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 1)}

private def label_lin13 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 1)}

private def label_lin14 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 1)}

private def label_lin15 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 1)}

private def label_lin16 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)}

private def label_lin17 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)}

private def label_lin18 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0)}

private def label_lin19 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)}

private def label_lin20 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 1), (1, 1, 0, 1)}

private def label_lin21 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1)}

private def label_lin22 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1)}

private def label_lin23 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0)}

private def label_lin24 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)}

private def label_lin25 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)}

private def label_lin26 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 1, 0, 1)}

private def label_lin27 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin28 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin29 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0)}

private def label_lin30 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)}

private def label_lin31 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 1, 0, 1)}

private def label_lin32 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)}

private def label_lin33 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin34 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin35 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)}

private def label_lin36 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1), (1, 0, 1, 1)}

private def label_lin37 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1), (0, 1, 1, 1)}

private def label_lin38 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 0, 1), (1, 1, 1, 1)}

private def label_lin39 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 1, 1)}

private def label_lin40 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 0, 1, 1)}

private def label_lin41 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 1, 1)}

private def label_lin42 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 1, 0), (1, 1, 0, 1), (0, 1, 1, 1)}

private def label_lin43 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 1, 1)}

private def label_lin44 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 1, 1)}

private def label_lin45 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)}

private def label_lin46 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)}

private def label_lin47 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)}

private def label_lin48 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 1, 1)}

private def label_lin49 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 0, 1, 1)}

private def label_lin50 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1)}

private def label_lin51 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0)}

private def label_lin52 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1)}

private def label_lin53 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def label_lin54 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)}

private def label_lin55 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def label_lin56 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def label_lin57 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1)}

private def label_lin58 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin59 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin60 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin61 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin62 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin63 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin64 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1)}

private def label_lin65 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}

private def label_lin66 : RowLabel := RowLabel.lin {(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 1)}

private def labelList : List RowLabel := [
  label_top,
  label_quad0,
  label_quad1,
  label_quad2,
  label_quad3,
  label_quad4,
  label_lin1,
  label_lin2,
  label_lin3,
  label_lin4,
  label_lin5,
  label_lin6,
  label_lin7,
  label_lin8,
  label_lin9,
  label_lin10,
  label_lin11,
  label_lin12,
  label_lin13,
  label_lin14,
  label_lin15,
  label_lin16,
  label_lin17,
  label_lin18,
  label_lin19,
  label_lin20,
  label_lin21,
  label_lin22,
  label_lin23,
  label_lin24,
  label_lin25,
  label_lin26,
  label_lin27,
  label_lin28,
  label_lin29,
  label_lin30,
  label_lin31,
  label_lin32,
  label_lin33,
  label_lin34,
  label_lin35,
  label_lin36,
  label_lin37,
  label_lin38,
  label_lin39,
  label_lin40,
  label_lin41,
  label_lin42,
  label_lin43,
  label_lin44,
  label_lin45,
  label_lin46,
  label_lin47,
  label_lin48,
  label_lin49,
  label_lin50,
  label_lin51,
  label_lin52,
  label_lin53,
  label_lin54,
  label_lin55,
  label_lin56,
  label_lin57,
  label_lin58,
  label_lin59,
  label_lin60,
  label_lin61,
  label_lin62,
  label_lin63,
  label_lin64,
  label_lin65,
  label_lin66]

private theorem rowList_fromLabels (split : Bool) :
    rowList split = labelList.map (RowLabel.elements split) := rfl

private theorem rowCount_fromLabel (split : Bool) (label : RowLabel) :
    rowCount (rowFinset split) (label.elements split) = labelCount split labelList label := by
  change ((rowList split).filter (fun t => decide (zeroRows (label.elements split) t))).length = _
  rw [rowList_fromLabels]
  apply count_filter_map

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldtop :
    rowCount (rowFinset false) (row_top false) = 1 := by
  change rowCount (rowFinset false) (label_top.elements false) = 1
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldquad0 :
    rowCount (rowFinset false) (row_quad0 false) = 72 := by
  change rowCount (rowFinset false) (label_quad0.elements false) = 72
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldquad1 :
    rowCount (rowFinset false) (row_quad1 false) = 71 := by
  change rowCount (rowFinset false) (label_quad1.elements false) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldquad2 :
    rowCount (rowFinset false) (row_quad2 false) = 71 := by
  change rowCount (rowFinset false) (label_quad2.elements false) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldquad3 :
    rowCount (rowFinset false) (row_quad3 false) = 71 := by
  change rowCount (rowFinset false) (label_quad3.elements false) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldquad4 :
    rowCount (rowFinset false) (row_quad4 false) = 71 := by
  change rowCount (rowFinset false) (label_quad4.elements false) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin1 :
    rowCount (rowFinset false) (row_lin1 false) = 9 := by
  change rowCount (rowFinset false) (label_lin1.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin2 :
    rowCount (rowFinset false) (row_lin2 false) = 9 := by
  change rowCount (rowFinset false) (label_lin2.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin3 :
    rowCount (rowFinset false) (row_lin3 false) = 9 := by
  change rowCount (rowFinset false) (label_lin3.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin4 :
    rowCount (rowFinset false) (row_lin4 false) = 9 := by
  change rowCount (rowFinset false) (label_lin4.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin5 :
    rowCount (rowFinset false) (row_lin5 false) = 9 := by
  change rowCount (rowFinset false) (label_lin5.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin6 :
    rowCount (rowFinset false) (row_lin6 false) = 9 := by
  change rowCount (rowFinset false) (label_lin6.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin7 :
    rowCount (rowFinset false) (row_lin7 false) = 9 := by
  change rowCount (rowFinset false) (label_lin7.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin8 :
    rowCount (rowFinset false) (row_lin8 false) = 9 := by
  change rowCount (rowFinset false) (label_lin8.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin9 :
    rowCount (rowFinset false) (row_lin9 false) = 9 := by
  change rowCount (rowFinset false) (label_lin9.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin10 :
    rowCount (rowFinset false) (row_lin10 false) = 9 := by
  change rowCount (rowFinset false) (label_lin10.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin11 :
    rowCount (rowFinset false) (row_lin11 false) = 9 := by
  change rowCount (rowFinset false) (label_lin11.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin12 :
    rowCount (rowFinset false) (row_lin12 false) = 9 := by
  change rowCount (rowFinset false) (label_lin12.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin13 :
    rowCount (rowFinset false) (row_lin13 false) = 9 := by
  change rowCount (rowFinset false) (label_lin13.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin14 :
    rowCount (rowFinset false) (row_lin14 false) = 9 := by
  change rowCount (rowFinset false) (label_lin14.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin15 :
    rowCount (rowFinset false) (row_lin15 false) = 9 := by
  change rowCount (rowFinset false) (label_lin15.elements false) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin16 :
    rowCount (rowFinset false) (row_lin16 false) = 6 := by
  change rowCount (rowFinset false) (label_lin16.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin17 :
    rowCount (rowFinset false) (row_lin17 false) = 5 := by
  change rowCount (rowFinset false) (label_lin17.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin18 :
    rowCount (rowFinset false) (row_lin18 false) = 5 := by
  change rowCount (rowFinset false) (label_lin18.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin19 :
    rowCount (rowFinset false) (row_lin19 false) = 6 := by
  change rowCount (rowFinset false) (label_lin19.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin20 :
    rowCount (rowFinset false) (row_lin20 false) = 5 := by
  change rowCount (rowFinset false) (label_lin20.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin21 :
    rowCount (rowFinset false) (row_lin21 false) = 5 := by
  change rowCount (rowFinset false) (label_lin21.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin22 :
    rowCount (rowFinset false) (row_lin22 false) = 6 := by
  change rowCount (rowFinset false) (label_lin22.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin23 :
    rowCount (rowFinset false) (row_lin23 false) = 6 := by
  change rowCount (rowFinset false) (label_lin23.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin24 :
    rowCount (rowFinset false) (row_lin24 false) = 5 := by
  change rowCount (rowFinset false) (label_lin24.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin25 :
    rowCount (rowFinset false) (row_lin25 false) = 5 := by
  change rowCount (rowFinset false) (label_lin25.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin26 :
    rowCount (rowFinset false) (row_lin26 false) = 5 := by
  change rowCount (rowFinset false) (label_lin26.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin27 :
    rowCount (rowFinset false) (row_lin27 false) = 5 := by
  change rowCount (rowFinset false) (label_lin27.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin28 :
    rowCount (rowFinset false) (row_lin28 false) = 6 := by
  change rowCount (rowFinset false) (label_lin28.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin29 :
    rowCount (rowFinset false) (row_lin29 false) = 5 := by
  change rowCount (rowFinset false) (label_lin29.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin30 :
    rowCount (rowFinset false) (row_lin30 false) = 6 := by
  change rowCount (rowFinset false) (label_lin30.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin31 :
    rowCount (rowFinset false) (row_lin31 false) = 6 := by
  change rowCount (rowFinset false) (label_lin31.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin32 :
    rowCount (rowFinset false) (row_lin32 false) = 5 := by
  change rowCount (rowFinset false) (label_lin32.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin33 :
    rowCount (rowFinset false) (row_lin33 false) = 5 := by
  change rowCount (rowFinset false) (label_lin33.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin34 :
    rowCount (rowFinset false) (row_lin34 false) = 5 := by
  change rowCount (rowFinset false) (label_lin34.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin35 :
    rowCount (rowFinset false) (row_lin35 false) = 6 := by
  change rowCount (rowFinset false) (label_lin35.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin36 :
    rowCount (rowFinset false) (row_lin36 false) = 6 := by
  change rowCount (rowFinset false) (label_lin36.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin37 :
    rowCount (rowFinset false) (row_lin37 false) = 5 := by
  change rowCount (rowFinset false) (label_lin37.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin38 :
    rowCount (rowFinset false) (row_lin38 false) = 5 := by
  change rowCount (rowFinset false) (label_lin38.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin39 :
    rowCount (rowFinset false) (row_lin39 false) = 5 := by
  change rowCount (rowFinset false) (label_lin39.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin40 :
    rowCount (rowFinset false) (row_lin40 false) = 5 := by
  change rowCount (rowFinset false) (label_lin40.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin41 :
    rowCount (rowFinset false) (row_lin41 false) = 6 := by
  change rowCount (rowFinset false) (label_lin41.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin42 :
    rowCount (rowFinset false) (row_lin42 false) = 6 := by
  change rowCount (rowFinset false) (label_lin42.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin43 :
    rowCount (rowFinset false) (row_lin43 false) = 5 := by
  change rowCount (rowFinset false) (label_lin43.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin44 :
    rowCount (rowFinset false) (row_lin44 false) = 5 := by
  change rowCount (rowFinset false) (label_lin44.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin45 :
    rowCount (rowFinset false) (row_lin45 false) = 6 := by
  change rowCount (rowFinset false) (label_lin45.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin46 :
    rowCount (rowFinset false) (row_lin46 false) = 5 := by
  change rowCount (rowFinset false) (label_lin46.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin47 :
    rowCount (rowFinset false) (row_lin47 false) = 5 := by
  change rowCount (rowFinset false) (label_lin47.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin48 :
    rowCount (rowFinset false) (row_lin48 false) = 6 := by
  change rowCount (rowFinset false) (label_lin48.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin49 :
    rowCount (rowFinset false) (row_lin49 false) = 6 := by
  change rowCount (rowFinset false) (label_lin49.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin50 :
    rowCount (rowFinset false) (row_lin50 false) = 6 := by
  change rowCount (rowFinset false) (label_lin50.elements false) = 6
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin51 :
    rowCount (rowFinset false) (row_lin51 false) = 5 := by
  change rowCount (rowFinset false) (label_lin51.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin52 :
    rowCount (rowFinset false) (row_lin52 false) = 5 := by
  change rowCount (rowFinset false) (label_lin52.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin53 :
    rowCount (rowFinset false) (row_lin53 false) = 5 := by
  change rowCount (rowFinset false) (label_lin53.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin54 :
    rowCount (rowFinset false) (row_lin54 false) = 5 := by
  change rowCount (rowFinset false) (label_lin54.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin55 :
    rowCount (rowFinset false) (row_lin55 false) = 5 := by
  change rowCount (rowFinset false) (label_lin55.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin56 :
    rowCount (rowFinset false) (row_lin56 false) = 5 := by
  change rowCount (rowFinset false) (label_lin56.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin57 :
    rowCount (rowFinset false) (row_lin57 false) = 5 := by
  change rowCount (rowFinset false) (label_lin57.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin58 :
    rowCount (rowFinset false) (row_lin58 false) = 5 := by
  change rowCount (rowFinset false) (label_lin58.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin59 :
    rowCount (rowFinset false) (row_lin59 false) = 5 := by
  change rowCount (rowFinset false) (label_lin59.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin60 :
    rowCount (rowFinset false) (row_lin60 false) = 5 := by
  change rowCount (rowFinset false) (label_lin60.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin61 :
    rowCount (rowFinset false) (row_lin61 false) = 5 := by
  change rowCount (rowFinset false) (label_lin61.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin62 :
    rowCount (rowFinset false) (row_lin62 false) = 5 := by
  change rowCount (rowFinset false) (label_lin62.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin63 :
    rowCount (rowFinset false) (row_lin63 false) = 5 := by
  change rowCount (rowFinset false) (label_lin63.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin64 :
    rowCount (rowFinset false) (row_lin64 false) = 5 := by
  change rowCount (rowFinset false) (label_lin64.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin65 :
    rowCount (rowFinset false) (row_lin65 false) = 5 := by
  change rowCount (rowFinset false) (label_lin65.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowFieldlin66 :
    rowCount (rowFinset false) (row_lin66 false) = 5 := by
  change rowCount (rowFinset false) (label_lin66.elements false) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
private theorem rowCountsField :
    (rowList false).map (rowCount (rowFinset false)) = [1, 72, 71, 71, 71, 71, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 5, 5, 6, 5, 5, 6, 6, 5, 5, 5, 5, 6, 5, 6, 6, 5, 5, 5, 6, 6, 5, 5, 5, 5, 6, 6, 5, 5, 6, 5, 5, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] :=
  congrArg₂ List.cons rowFieldtop (
    congrArg₂ List.cons rowFieldquad0 (
    congrArg₂ List.cons rowFieldquad1 (
    congrArg₂ List.cons rowFieldquad2 (
    congrArg₂ List.cons rowFieldquad3 (
    congrArg₂ List.cons rowFieldquad4 (
    congrArg₂ List.cons rowFieldlin1 (
    congrArg₂ List.cons rowFieldlin2 (
    congrArg₂ List.cons rowFieldlin3 (
    congrArg₂ List.cons rowFieldlin4 (
    congrArg₂ List.cons rowFieldlin5 (
    congrArg₂ List.cons rowFieldlin6 (
    congrArg₂ List.cons rowFieldlin7 (
    congrArg₂ List.cons rowFieldlin8 (
    congrArg₂ List.cons rowFieldlin9 (
    congrArg₂ List.cons rowFieldlin10 (
    congrArg₂ List.cons rowFieldlin11 (
    congrArg₂ List.cons rowFieldlin12 (
    congrArg₂ List.cons rowFieldlin13 (
    congrArg₂ List.cons rowFieldlin14 (
    congrArg₂ List.cons rowFieldlin15 (
    congrArg₂ List.cons rowFieldlin16 (
    congrArg₂ List.cons rowFieldlin17 (
    congrArg₂ List.cons rowFieldlin18 (
    congrArg₂ List.cons rowFieldlin19 (
    congrArg₂ List.cons rowFieldlin20 (
    congrArg₂ List.cons rowFieldlin21 (
    congrArg₂ List.cons rowFieldlin22 (
    congrArg₂ List.cons rowFieldlin23 (
    congrArg₂ List.cons rowFieldlin24 (
    congrArg₂ List.cons rowFieldlin25 (
    congrArg₂ List.cons rowFieldlin26 (
    congrArg₂ List.cons rowFieldlin27 (
    congrArg₂ List.cons rowFieldlin28 (
    congrArg₂ List.cons rowFieldlin29 (
    congrArg₂ List.cons rowFieldlin30 (
    congrArg₂ List.cons rowFieldlin31 (
    congrArg₂ List.cons rowFieldlin32 (
    congrArg₂ List.cons rowFieldlin33 (
    congrArg₂ List.cons rowFieldlin34 (
    congrArg₂ List.cons rowFieldlin35 (
    congrArg₂ List.cons rowFieldlin36 (
    congrArg₂ List.cons rowFieldlin37 (
    congrArg₂ List.cons rowFieldlin38 (
    congrArg₂ List.cons rowFieldlin39 (
    congrArg₂ List.cons rowFieldlin40 (
    congrArg₂ List.cons rowFieldlin41 (
    congrArg₂ List.cons rowFieldlin42 (
    congrArg₂ List.cons rowFieldlin43 (
    congrArg₂ List.cons rowFieldlin44 (
    congrArg₂ List.cons rowFieldlin45 (
    congrArg₂ List.cons rowFieldlin46 (
    congrArg₂ List.cons rowFieldlin47 (
    congrArg₂ List.cons rowFieldlin48 (
    congrArg₂ List.cons rowFieldlin49 (
    congrArg₂ List.cons rowFieldlin50 (
    congrArg₂ List.cons rowFieldlin51 (
    congrArg₂ List.cons rowFieldlin52 (
    congrArg₂ List.cons rowFieldlin53 (
    congrArg₂ List.cons rowFieldlin54 (
    congrArg₂ List.cons rowFieldlin55 (
    congrArg₂ List.cons rowFieldlin56 (
    congrArg₂ List.cons rowFieldlin57 (
    congrArg₂ List.cons rowFieldlin58 (
    congrArg₂ List.cons rowFieldlin59 (
    congrArg₂ List.cons rowFieldlin60 (
    congrArg₂ List.cons rowFieldlin61 (
    congrArg₂ List.cons rowFieldlin62 (
    congrArg₂ List.cons rowFieldlin63 (
    congrArg₂ List.cons rowFieldlin64 (
    congrArg₂ List.cons rowFieldlin65 (
    congrArg₂ List.cons rowFieldlin66 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem totalField : (zeroPairs (classifyRows false)).card = 762 := by
  rw [rowFinset_eq, zero_pairs_row_sum, rowFinset_sum, rowCountsField]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplittop :
    rowCount (rowFinset true) (row_top true) = 1 := by
  change rowCount (rowFinset true) (label_top.elements true) = 1
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitquad0 :
    rowCount (rowFinset true) (row_quad0 true) = 72 := by
  change rowCount (rowFinset true) (label_quad0.elements true) = 72
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitquad1 :
    rowCount (rowFinset true) (row_quad1 true) = 71 := by
  change rowCount (rowFinset true) (label_quad1.elements true) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitquad2 :
    rowCount (rowFinset true) (row_quad2 true) = 71 := by
  change rowCount (rowFinset true) (label_quad2.elements true) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitquad3 :
    rowCount (rowFinset true) (row_quad3 true) = 71 := by
  change rowCount (rowFinset true) (label_quad3.elements true) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitquad4 :
    rowCount (rowFinset true) (row_quad4 true) = 71 := by
  change rowCount (rowFinset true) (label_quad4.elements true) = 71
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin1 :
    rowCount (rowFinset true) (row_lin1 true) = 9 := by
  change rowCount (rowFinset true) (label_lin1.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin2 :
    rowCount (rowFinset true) (row_lin2 true) = 9 := by
  change rowCount (rowFinset true) (label_lin2.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin3 :
    rowCount (rowFinset true) (row_lin3 true) = 9 := by
  change rowCount (rowFinset true) (label_lin3.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin4 :
    rowCount (rowFinset true) (row_lin4 true) = 9 := by
  change rowCount (rowFinset true) (label_lin4.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin5 :
    rowCount (rowFinset true) (row_lin5 true) = 9 := by
  change rowCount (rowFinset true) (label_lin5.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin6 :
    rowCount (rowFinset true) (row_lin6 true) = 9 := by
  change rowCount (rowFinset true) (label_lin6.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin7 :
    rowCount (rowFinset true) (row_lin7 true) = 9 := by
  change rowCount (rowFinset true) (label_lin7.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin8 :
    rowCount (rowFinset true) (row_lin8 true) = 9 := by
  change rowCount (rowFinset true) (label_lin8.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin9 :
    rowCount (rowFinset true) (row_lin9 true) = 9 := by
  change rowCount (rowFinset true) (label_lin9.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin10 :
    rowCount (rowFinset true) (row_lin10 true) = 9 := by
  change rowCount (rowFinset true) (label_lin10.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin11 :
    rowCount (rowFinset true) (row_lin11 true) = 9 := by
  change rowCount (rowFinset true) (label_lin11.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin12 :
    rowCount (rowFinset true) (row_lin12 true) = 9 := by
  change rowCount (rowFinset true) (label_lin12.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin13 :
    rowCount (rowFinset true) (row_lin13 true) = 9 := by
  change rowCount (rowFinset true) (label_lin13.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin14 :
    rowCount (rowFinset true) (row_lin14 true) = 9 := by
  change rowCount (rowFinset true) (label_lin14.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin15 :
    rowCount (rowFinset true) (row_lin15 true) = 9 := by
  change rowCount (rowFinset true) (label_lin15.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin16 :
    rowCount (rowFinset true) (row_lin16 true) = 9 := by
  change rowCount (rowFinset true) (label_lin16.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin17 :
    rowCount (rowFinset true) (row_lin17 true) = 5 := by
  change rowCount (rowFinset true) (label_lin17.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin18 :
    rowCount (rowFinset true) (row_lin18 true) = 5 := by
  change rowCount (rowFinset true) (label_lin18.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin19 :
    rowCount (rowFinset true) (row_lin19 true) = 5 := by
  change rowCount (rowFinset true) (label_lin19.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin20 :
    rowCount (rowFinset true) (row_lin20 true) = 5 := by
  change rowCount (rowFinset true) (label_lin20.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin21 :
    rowCount (rowFinset true) (row_lin21 true) = 5 := by
  change rowCount (rowFinset true) (label_lin21.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin22 :
    rowCount (rowFinset true) (row_lin22 true) = 5 := by
  change rowCount (rowFinset true) (label_lin22.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin23 :
    rowCount (rowFinset true) (row_lin23 true) = 5 := by
  change rowCount (rowFinset true) (label_lin23.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin24 :
    rowCount (rowFinset true) (row_lin24 true) = 5 := by
  change rowCount (rowFinset true) (label_lin24.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin25 :
    rowCount (rowFinset true) (row_lin25 true) = 5 := by
  change rowCount (rowFinset true) (label_lin25.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin26 :
    rowCount (rowFinset true) (row_lin26 true) = 5 := by
  change rowCount (rowFinset true) (label_lin26.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin27 :
    rowCount (rowFinset true) (row_lin27 true) = 5 := by
  change rowCount (rowFinset true) (label_lin27.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin28 :
    rowCount (rowFinset true) (row_lin28 true) = 5 := by
  change rowCount (rowFinset true) (label_lin28.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin29 :
    rowCount (rowFinset true) (row_lin29 true) = 5 := by
  change rowCount (rowFinset true) (label_lin29.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin30 :
    rowCount (rowFinset true) (row_lin30 true) = 5 := by
  change rowCount (rowFinset true) (label_lin30.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin31 :
    rowCount (rowFinset true) (row_lin31 true) = 5 := by
  change rowCount (rowFinset true) (label_lin31.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin32 :
    rowCount (rowFinset true) (row_lin32 true) = 5 := by
  change rowCount (rowFinset true) (label_lin32.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin33 :
    rowCount (rowFinset true) (row_lin33 true) = 5 := by
  change rowCount (rowFinset true) (label_lin33.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin34 :
    rowCount (rowFinset true) (row_lin34 true) = 5 := by
  change rowCount (rowFinset true) (label_lin34.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin35 :
    rowCount (rowFinset true) (row_lin35 true) = 9 := by
  change rowCount (rowFinset true) (label_lin35.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin36 :
    rowCount (rowFinset true) (row_lin36 true) = 5 := by
  change rowCount (rowFinset true) (label_lin36.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin37 :
    rowCount (rowFinset true) (row_lin37 true) = 5 := by
  change rowCount (rowFinset true) (label_lin37.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin38 :
    rowCount (rowFinset true) (row_lin38 true) = 5 := by
  change rowCount (rowFinset true) (label_lin38.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin39 :
    rowCount (rowFinset true) (row_lin39 true) = 5 := by
  change rowCount (rowFinset true) (label_lin39.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin40 :
    rowCount (rowFinset true) (row_lin40 true) = 5 := by
  change rowCount (rowFinset true) (label_lin40.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin41 :
    rowCount (rowFinset true) (row_lin41 true) = 9 := by
  change rowCount (rowFinset true) (label_lin41.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin42 :
    rowCount (rowFinset true) (row_lin42 true) = 5 := by
  change rowCount (rowFinset true) (label_lin42.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin43 :
    rowCount (rowFinset true) (row_lin43 true) = 5 := by
  change rowCount (rowFinset true) (label_lin43.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin44 :
    rowCount (rowFinset true) (row_lin44 true) = 5 := by
  change rowCount (rowFinset true) (label_lin44.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin45 :
    rowCount (rowFinset true) (row_lin45 true) = 5 := by
  change rowCount (rowFinset true) (label_lin45.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin46 :
    rowCount (rowFinset true) (row_lin46 true) = 9 := by
  change rowCount (rowFinset true) (label_lin46.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin47 :
    rowCount (rowFinset true) (row_lin47 true) = 5 := by
  change rowCount (rowFinset true) (label_lin47.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin48 :
    rowCount (rowFinset true) (row_lin48 true) = 9 := by
  change rowCount (rowFinset true) (label_lin48.elements true) = 9
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin49 :
    rowCount (rowFinset true) (row_lin49 true) = 5 := by
  change rowCount (rowFinset true) (label_lin49.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin50 :
    rowCount (rowFinset true) (row_lin50 true) = 5 := by
  change rowCount (rowFinset true) (label_lin50.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin51 :
    rowCount (rowFinset true) (row_lin51 true) = 5 := by
  change rowCount (rowFinset true) (label_lin51.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin52 :
    rowCount (rowFinset true) (row_lin52 true) = 5 := by
  change rowCount (rowFinset true) (label_lin52.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin53 :
    rowCount (rowFinset true) (row_lin53 true) = 5 := by
  change rowCount (rowFinset true) (label_lin53.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin54 :
    rowCount (rowFinset true) (row_lin54 true) = 5 := by
  change rowCount (rowFinset true) (label_lin54.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin55 :
    rowCount (rowFinset true) (row_lin55 true) = 5 := by
  change rowCount (rowFinset true) (label_lin55.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin56 :
    rowCount (rowFinset true) (row_lin56 true) = 5 := by
  change rowCount (rowFinset true) (label_lin56.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin57 :
    rowCount (rowFinset true) (row_lin57 true) = 5 := by
  change rowCount (rowFinset true) (label_lin57.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin58 :
    rowCount (rowFinset true) (row_lin58 true) = 5 := by
  change rowCount (rowFinset true) (label_lin58.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin59 :
    rowCount (rowFinset true) (row_lin59 true) = 5 := by
  change rowCount (rowFinset true) (label_lin59.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin60 :
    rowCount (rowFinset true) (row_lin60 true) = 5 := by
  change rowCount (rowFinset true) (label_lin60.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin61 :
    rowCount (rowFinset true) (row_lin61 true) = 5 := by
  change rowCount (rowFinset true) (label_lin61.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin62 :
    rowCount (rowFinset true) (row_lin62 true) = 5 := by
  change rowCount (rowFinset true) (label_lin62.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin63 :
    rowCount (rowFinset true) (row_lin63 true) = 5 := by
  change rowCount (rowFinset true) (label_lin63.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin64 :
    rowCount (rowFinset true) (row_lin64 true) = 5 := by
  change rowCount (rowFinset true) (label_lin64.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin65 :
    rowCount (rowFinset true) (row_lin65 true) = 5 := by
  change rowCount (rowFinset true) (label_lin65.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rowSplitlin66 :
    rowCount (rowFinset true) (row_lin66 true) = 5 := by
  change rowCount (rowFinset true) (label_lin66.elements true) = 5
  rw [rowCount_fromLabel]
  decide

set_option maxRecDepth 8192 in
private theorem rowCountsSplit :
    (rowList true).map (rowCount (rowFinset true)) = [1, 72, 71, 71, 71, 71, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5, 5, 5, 9, 5, 5, 5, 5, 9, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] :=
  congrArg₂ List.cons rowSplittop (
    congrArg₂ List.cons rowSplitquad0 (
    congrArg₂ List.cons rowSplitquad1 (
    congrArg₂ List.cons rowSplitquad2 (
    congrArg₂ List.cons rowSplitquad3 (
    congrArg₂ List.cons rowSplitquad4 (
    congrArg₂ List.cons rowSplitlin1 (
    congrArg₂ List.cons rowSplitlin2 (
    congrArg₂ List.cons rowSplitlin3 (
    congrArg₂ List.cons rowSplitlin4 (
    congrArg₂ List.cons rowSplitlin5 (
    congrArg₂ List.cons rowSplitlin6 (
    congrArg₂ List.cons rowSplitlin7 (
    congrArg₂ List.cons rowSplitlin8 (
    congrArg₂ List.cons rowSplitlin9 (
    congrArg₂ List.cons rowSplitlin10 (
    congrArg₂ List.cons rowSplitlin11 (
    congrArg₂ List.cons rowSplitlin12 (
    congrArg₂ List.cons rowSplitlin13 (
    congrArg₂ List.cons rowSplitlin14 (
    congrArg₂ List.cons rowSplitlin15 (
    congrArg₂ List.cons rowSplitlin16 (
    congrArg₂ List.cons rowSplitlin17 (
    congrArg₂ List.cons rowSplitlin18 (
    congrArg₂ List.cons rowSplitlin19 (
    congrArg₂ List.cons rowSplitlin20 (
    congrArg₂ List.cons rowSplitlin21 (
    congrArg₂ List.cons rowSplitlin22 (
    congrArg₂ List.cons rowSplitlin23 (
    congrArg₂ List.cons rowSplitlin24 (
    congrArg₂ List.cons rowSplitlin25 (
    congrArg₂ List.cons rowSplitlin26 (
    congrArg₂ List.cons rowSplitlin27 (
    congrArg₂ List.cons rowSplitlin28 (
    congrArg₂ List.cons rowSplitlin29 (
    congrArg₂ List.cons rowSplitlin30 (
    congrArg₂ List.cons rowSplitlin31 (
    congrArg₂ List.cons rowSplitlin32 (
    congrArg₂ List.cons rowSplitlin33 (
    congrArg₂ List.cons rowSplitlin34 (
    congrArg₂ List.cons rowSplitlin35 (
    congrArg₂ List.cons rowSplitlin36 (
    congrArg₂ List.cons rowSplitlin37 (
    congrArg₂ List.cons rowSplitlin38 (
    congrArg₂ List.cons rowSplitlin39 (
    congrArg₂ List.cons rowSplitlin40 (
    congrArg₂ List.cons rowSplitlin41 (
    congrArg₂ List.cons rowSplitlin42 (
    congrArg₂ List.cons rowSplitlin43 (
    congrArg₂ List.cons rowSplitlin44 (
    congrArg₂ List.cons rowSplitlin45 (
    congrArg₂ List.cons rowSplitlin46 (
    congrArg₂ List.cons rowSplitlin47 (
    congrArg₂ List.cons rowSplitlin48 (
    congrArg₂ List.cons rowSplitlin49 (
    congrArg₂ List.cons rowSplitlin50 (
    congrArg₂ List.cons rowSplitlin51 (
    congrArg₂ List.cons rowSplitlin52 (
    congrArg₂ List.cons rowSplitlin53 (
    congrArg₂ List.cons rowSplitlin54 (
    congrArg₂ List.cons rowSplitlin55 (
    congrArg₂ List.cons rowSplitlin56 (
    congrArg₂ List.cons rowSplitlin57 (
    congrArg₂ List.cons rowSplitlin58 (
    congrArg₂ List.cons rowSplitlin59 (
    congrArg₂ List.cons rowSplitlin60 (
    congrArg₂ List.cons rowSplitlin61 (
    congrArg₂ List.cons rowSplitlin62 (
    congrArg₂ List.cons rowSplitlin63 (
    congrArg₂ List.cons rowSplitlin64 (
    congrArg₂ List.cons rowSplitlin65 (
    congrArg₂ List.cons rowSplitlin66 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem totalSplit : (zeroPairs (classifyRows true)).card = 767 := by
  rw [rowFinset_eq, zero_pairs_row_sum, rowFinset_sum, rowCountsSplit]
  rfl

theorem fieldIdealCountViaOrderIso : (classifyRows true).card = 72 := by
  rw [← ideal_card _ (fun _ => classifyRows_sound true) (classifyRows_complete true),
      ← Nat.card_congr orderIso.toEquiv,
      ideal_card _ (fun _ => classifyRows_sound false) (classifyRows_complete false),
      fieldIdealCountChunked]

end IdealZeroProduct
