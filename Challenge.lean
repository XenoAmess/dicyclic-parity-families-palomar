module

public import Std

@[expose] public section
instance (priority := high) Dicyclic.nonzero4 : NeZero 4 := ⟨Nat.succ_ne_zero 3⟩
instance (priority := high) Dicyclic.nonzero2 : NeZero 2 := ⟨Nat.succ_ne_zero 1⟩
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
end Base
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
end Presentation
end Lattice
end Dicyclic.Inversion
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)
noncomputable def cyclicInternal (d : Domain A) (z : A) := restrict (points d) (fun s => Cyclic z (inner s.val))
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
variable {k : Nat} [NeZero k]
namespace TwoFactors
end TwoFactors
end Dicyclic.Types
namespace Dicyclic.PSOS
end Dicyclic.PSOS
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
variable {x : A} {m : Nat}
end
end Dicyclic.OrderTypes
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]
def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)
end Dicyclic.Newton
namespace Dicyclic.Cancellation
end Dicyclic.Cancellation
namespace Dicyclic.Bounds
def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n
def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)
def tri (n : Nat) := n*(n+1)/2
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
end Dicyclic.Bounds
namespace Dicyclic.Mixed
open Dicyclic.Bounds
def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d
def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i
def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)
def block (s d p v : Nat) : Nat := sigma (p+1) fun i => if i ≤ 12 ∧ p-i ≤ 12 then sigma (v+1) fun j => if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then wt s d i j * wt s d (p-i) (v-j) else 0 else 0
def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)
def series (s d : Nat) (top : Bool) := sigma 25 fun p => sigma 25 fun v => block s d p v * sigma 7 (fun t => term s d p v t top)
def errorD (d : Nat) := 512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))
def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)
end Dicyclic.Mixed
namespace Dicyclic.Mixed
end Dicyclic.Mixed
namespace Dicyclic.Tails
def q (n : Nat) : Rat := (1/2 : Rat)^n
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
def recip (a : Nat) := (P a)⁻¹
def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n
def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n
def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f
def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
variable {α : Type}
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1
namespace Params
variable (p : Params)
def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance
def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
end Params
namespace Params
variable (p : Params)
end Params
open Dicyclic.Bounds
open Dicyclic.Bounds Dicyclic.Mixed
open Dicyclic.Bounds
open Dicyclic.Mixed
open Dicyclic.Mixed Dicyclic.Bounds
open Dicyclic.Mixed
end Dicyclic.Tails
namespace Dicyclic.Spectral
end Dicyclic.Spectral
namespace Dicyclic.Variation
open Dicyclic.Tails
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e
def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t
def limitCut (p : Params) (f : Kernel) (y : Rat) := ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧ y*b < box L (weightTest p.mass f)
def Within (cut : Rat → Prop) (x e : Rat) := (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)
def piTerm (d t : Nat) := q (t*(t+d)) * (recip t * recip (t+d))
end Dicyclic.Variation
namespace Dicyclic.MatrixHit
open Classical
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n
def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)
def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c
def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2
def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
end Dicyclic.MatrixHit
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
def kerSize (r c : Nat) (M : Mat r c) : Nat := vectors c (fun x => if act r c M x = zero r then 1 else 0)
end
end Dicyclic.MatrixHit
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.CyclicLimits
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def ExpFour (A : Type) [IntModule A] := ∀ a : A, (4 : Nat) • a = 0
variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2
omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by sorry
def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj
abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)
def OfType (B : Type) [IntModule B] (n m : Nat) := ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧ ∀ a b, f (a+b) = f a + f b
def family (D : Domain A) (E : Domain B) (p : Projection z B) := combined (inside (cyclicInternal D z)) (cyclicExt p E)
def degree (D : Domain A) (E : Domain B) (p : Projection z B) : Rat := (pairs z (family D E p) : Rat) / ((family D E p (fun _ => 1))^2 : Nat)
end
end Dicyclic.CyclicLimits
namespace Dicyclic.InternalBounds
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
variable {n m r b c : Nat}
variable {A B : Type} [IntModule A] [IntModule B]
variable {d : Domain A}
variable {z : A}
def pairProbability (z : A) (F : Family A) : Rat := (pairs z F : Rat) / ((F (fun _ => 1) ^ 2 : Nat) : Rat)
end
end Dicyclic.InternalBounds
namespace Dicyclic.Cover
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A B C : Type} [IntModule A] [IntModule B] [IntModule C] {z : A}
variable {r n m i b c : Nat}
abbrev Free (r : Nat) := Fin r → Fin 4
def freeDomain (r : Nat) := vectors (finDom 4) r
def residue (a : Fin 4) := Fin.ofNat 2 a.val
namespace Onto
end Onto
end
end Dicyclic.Cover
namespace Dicyclic.Flags
end Dicyclic.Flags
namespace Dicyclic.RelativeFlags
end Dicyclic.RelativeFlags
namespace Dicyclic.KernelFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {U S T : A → Prop} {m n r c b : Nat}
def unitDomain : Domain Unit := ⟨[()],by simp,fun u => by cases u; simp⟩
def boolDomain : Domain Bool := ⟨[false,true],by decide,fun u => by cases u <;> simp⟩
def vecDomain : (n : Nat) → Domain (V n)
  | 0 => unitDomain
  | n+1 => prodDomain boolDomain (vecDomain n)
def matDomain (r : Nat) : (c : Nat) → Domain (Mat r c)
  | 0 => unitDomain
  | c+1 => prodDomain (vecDomain r) (matDomain r c)
namespace Basis
end Basis
end
end Dicyclic.KernelFlags
namespace Dicyclic.GaussianProducts
end Dicyclic.GaussianProducts
namespace Dicyclic.MomentLaw
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton
namespace Law
variable (μ : Law)
end Law
def Together (f h : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε
def cut (v : Nat → Rat) (x : Rat) := ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n
def Regular (f : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε
end Dicyclic.MomentLaw
namespace Dicyclic.IntersectionLimit
end Dicyclic.IntersectionLimit
namespace Dicyclic.MomentWeights
end Dicyclic.MomentWeights
namespace Dicyclic.OffsetShift
end Dicyclic.OffsetShift
namespace Dicyclic.SignedTest
end Dicyclic.SignedTest
namespace Dicyclic.FlagMoments
end Dicyclic.FlagMoments
namespace Dicyclic.MomentTail
end Dicyclic.MomentTail
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {X Y X' Y' : Type}
def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)
open Dicyclic.InternalBounds Dicyclic.MomentLaw
variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}
end
end Dicyclic.NullLaw
namespace Dicyclic.MarkedWeights
end Dicyclic.MarkedWeights
namespace Dicyclic.ActualLaw
end Dicyclic.ActualLaw
namespace Dicyclic.MomentDom
end Dicyclic.MomentDom
namespace Dicyclic.MomentFinite
end Dicyclic.MomentFinite
namespace Dicyclic.MomentReindex
end Dicyclic.MomentReindex
namespace Dicyclic.MomentTransfer
end Dicyclic.MomentTransfer
namespace Dicyclic.MomentSeries
end Dicyclic.MomentSeries
namespace Dicyclic.MomentLimit
end Dicyclic.MomentLimit
namespace Dicyclic.NullMoments
end Dicyclic.NullMoments
namespace Dicyclic.NullTransform
end Dicyclic.NullTransform
namespace Dicyclic.ParityMatch
end Dicyclic.ParityMatch
namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}
namespace Target
end Target
def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)
def loss (M : Mat k j) := k - (imageSize M).log2
end
end Dicyclic.LiftMaps
namespace Dicyclic.KernelLaw
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw
open Dicyclic.Tails Dicyclic.Variation
open scoped Classical
noncomputable section
variable {X Y : Type} {A : Type} [IntModule A] {S U T P P' : A → Prop}
variable {b b' c c' m n r j k : Nat}
def rs (d : Domain X) := sum d.items
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) := rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)
def lastMap (f : Nat → Rat) (k j : Nat) := avg (matDomain k j) (fun _ => True) (fun N => f (loss N))
def experiment (f : Nat → Rat) (k l c : Nat) := avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))
def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t => experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)
end
end Dicyclic.KernelLaw
namespace Dicyclic.TestLimit
end Dicyclic.TestLimit
namespace Dicyclic.FlagScale
end Dicyclic.FlagScale
namespace Dicyclic.FlagLaw
end Dicyclic.FlagLaw
namespace Dicyclic.FlagBox
end Dicyclic.FlagBox
namespace Dicyclic.ProjectedLaw
end Dicyclic.ProjectedLaw
namespace Dicyclic.FlagPairs
end Dicyclic.FlagPairs
namespace Dicyclic.FlagPairs
end Dicyclic.FlagPairs
namespace Dicyclic.ActualTests
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.KernelLaw Dicyclic.ActualLaw Dicyclic.FlagBox
def parameters (s m : Nat) : Params := ⟨s%2,m%2,m/2,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1)),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))⟩
def event (s m : Nat) (f : Nat → Rat) := limitCut (parameters s m) (trial (parameters s m) f)
def ranks (s m i : Nat) := 2*i+2+(s+m)%2
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.Cover
open scoped Classical
noncomputable section
end
end Dicyclic.ActualTests
namespace Dicyclic.Rectangular
end Dicyclic.Rectangular
namespace Dicyclic.Growth
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Rectangular
def atom (s : Nat) (i : Int) := gauss (1-(s:Int)) i
def x (s : Nat) (i u : Int) := i+u-s
def integrand (y : Int) (t : Nat) (top : Bool) := piTerm y.natAbs t * (if top then 1-q (t+(-y).toNat) else 1)
def inner (y : Int) (L : Nat) (top : Bool) := sum (unsigned L) fun t => integrand y t top
def part (s L : Nat) (top : Bool) := sum (signed L) fun i => sum (signed L) fun u => atom s i * (atom s u * inner (x s i u) L top)
def center (s L : Nat) := part s L true / part s L false
def code (j L : Nat) := if j = 0 then center 0 L * center 0 L else if j = 1 then center 0 L * center 1 L else center 1 L * center 1 L
def Cluster (obs : Nat → Nat → Rat) (v : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ n m L, N ≤ n ∧ N ≤ m ∧ N ≤ L ∧ Close (obs n m) (v L) ε
end Dicyclic.Growth
namespace Dicyclic.Tails
end Dicyclic.Tails
namespace Dicyclic.MatrixMean
end Dicyclic.MatrixMean
namespace Dicyclic.SubgroupLimits
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.ActualTests
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A} {n m s : Nat}
def degree (D : Domain A) (E : Domain B) (p : Projection z B) := pairProbability z (combined (inside (allInternal D)) ((presentation E).outside p))
inductive Realizes (n m : Nat) : Rat → Prop where
  | group {A B : Type} [IntModule A] [IntModule B] {z : A}
      (D : Domain A) (E : Domain B) (p : Projection z B) (h : ExpFour A)
      (hb : OfType B n m) : Realizes n m (degree D E p)
def mean (s m : Nat) := event s m q
def rate (n : Nat) := 14872398004736 * q (n/2)
variable {n m s : Nat} {R : Nat → Nat} {v : Nat → Rat}
def Sequence (m : Nat) (v : Nat → Rat) := ∀ n, 2 ≤ n → Realizes n m (v n)
def Family (v : Nat → Nat → Rat) := ∀ n m, 2 ≤ n → Realizes n m (v n m)
def Three (w : Nat → Nat → Rat) := (∀ v, Regular v → (Growth.Cluster w v ↔ ∃ j, j ≤ 2 ∧ Together v (Growth.code j))) ∧ (∀ j, j ≤ 2 → Regular (Growth.code j) ∧ Growth.Cluster w (Growth.code j)) ∧ (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Together (Growth.code i) (Growth.code j)) ∧ (∀ L, Growth.code 1 L * Growth.code 1 L = Growth.code 0 L * Growth.code 2 L)
end
end Dicyclic.SubgroupLimits
namespace Dicyclic.SpecialCases
set_option Elab.async false
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.OrderTypes Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.Cover Dicyclic.SubgroupLimits Dicyclic.Tails Dicyclic.ActualTests Dicyclic.Variation Dicyclic.MomentLaw
variable {n m : Nat}
theorem coords_type (n m : Nat) : OfType (Coordinates n m) n m := by sorry
theorem free_type (n : Nat) : OfType (Free n) n 0 := by sorry
theorem free_exp (n : Nat) : ExpFour (Free n) := by sorry
theorem short_exp (n : Nat) : ExpFour (Free n × Fin 2) := by sorry
def trivialProjection (n : Nat) : Projection (0 : Free n) (Free n) where
  map := id
  surj x := ⟨x,rfl⟩
  plus _ _ := rfl
  kernel _ := ⟨fun a => .inl a, fun a => a.elim id id⟩
def shortProjection (n : Nat) :
    Projection ((0:Free n), (1:Fin 2)) (Free n) where
  map := Prod.fst
  surj x := ⟨(x,0),rfl⟩
  plus _ _ := rfl
  kernel := by
    rintro ⟨x,y⟩
    change x=0 ↔ (x,y)=(0,0) ∨ (x,y)=(0,1)
    have h : y=0 ∨ y=1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) y
    exact ⟨fun e => h.elim (fun a => .inl (Prod.ext e a)) (fun a => .inr (Prod.ext e a)),
      fun e => e.elim (fun a => congrArg Prod.fst a) (fun a => congrArg Prod.fst a)⟩
def swap (i j : Fin (n+1)) : Fin (n+1) := if j = i then 0 else if j=0 then i else j
theorem swap_zero (i : Fin (n+1)) : swap i 0 = i := by sorry
theorem swap_swap (i j : Fin (n+1)) : swap i (swap i j) = j := by sorry
theorem pivot {z : Free (n+1)} (hz : z+z=0) (hn : z ≠ 0) : ∃ i, z i = 2 := by sorry
variable {n : Nat}
def removed (z : Free (n+1)) (i : Fin (n+1)) (x : Free (n+1)) : Free n := fun j => x (swap i j.succ) - if z (swap i j.succ) = 0 then 0 else x i
def quotientMap (z : Free (n+1)) (i : Fin (n+1)) (x : Free (n+1)) : Coordinates n 1 := (removed z i x, fun _ => residue (x i))
theorem quotient_add (z : Free (n+1)) (i : Fin (n+1)) (x y : Free (n+1)) : quotientMap z i (x+y) = quotientMap z i x + quotientMap z i y := by sorry
theorem quotient_surj (z : Free (n+1)) (i : Fin (n+1)) : Function.Surjective (quotientMap z i) := by sorry
theorem extensional {x y : Free (n+1)} (i : Fin (n+1)) (h : x i=y i) (h' : ∀ j : Fin n, x (swap i j.succ) = y (swap i j.succ)) : x=y := by sorry
variable {n : Nat} {z : Free (n+1)}
theorem quotient_kernel (hz : z+z=0) {i : Fin (n+1)} (hi : z i=2) (x : Free (n+1)) : quotientMap z i x = 0 ↔ squareSpan z x := by sorry
noncomputable def longProjection (hz : z+z=0) (hn : z ≠ 0) :
    Projection z (Coordinates n 1) where
  map := quotientMap z (Classical.choose (pivot hz hn))
  surj := quotient_surj _ _
  plus := quotient_add _ _
  kernel := quotient_kernel hz (Classical.choose_spec (pivot hz hn))
noncomputable section
def shortDomain (n : Nat) := prodDomain (freeDomain n) (finDom 2)
def quotientDomain (n : Nat) := prodDomain (freeDomain n) (vectors (finDom 2) 1)
def zeroDegree (n : Nat) := SubgroupLimits.degree (freeDomain n) (freeDomain n) (trivialProjection n)
def shortDegree (n : Nat) := SubgroupLimits.degree (shortDomain n) (freeDomain n) (shortProjection n)
def longDegree (n : Nat) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) := SubgroupLimits.degree (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)
theorem zero_sequence : Sequence 0 zeroDegree := by sorry
theorem short_sequence : Sequence 0 shortDegree := by sorry
theorem long_sequence (z : ∀ n, Free (n+1)) (hz : ∀ n, z n + z n=0) (hn : ∀ n, z n ≠ 0) : Sequence 1 (fun n => longDegree n (z n) (hz n) (hn n)) := by sorry
theorem three_rows (n : Nat) (hr : 2 ≤ n) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) : Within (mean (n%2) 0) (zeroDegree n) (rate n) ∧ Within (mean 0 1) (longDegree n z hz hn) (rate n) ∧ Within (mean (n%2) 0) (shortDegree n) (rate n) := by sorry
theorem long_limit (z : ∀ n, Free (n+1)) (hz : ∀ n, z n + z n=0) (hn : ∀ n, z n ≠ 0) : Regular (fun n => longDegree n (z n) (hz n) (hn n)) ∧ cut (fun n => longDegree n (z n) (hz n) (hn n)) = mean 0 1 := by sorry
theorem rows_separate : ∃ x : Rat, ∀ v : Nat → Rat, v=zeroDegree ∨ v=shortDegree → (∀ y, cut (fun i => v (ranks 1 0 i)) y → y<x) ∧ cut (fun i => v (ranks 0 0 i)) (x+4274/10000000) := by sorry
open scoped Classical
theorem same_rank (n : Nat) (hr : 2 ≤ n) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) : Within (mean ((n+1)%2) 0) (zeroDegree (n+1)) (rate (n+1)) ∧ Within (mean 0 1) (longDegree n z hz hn) (2*rate (n+1)) ∧ Within (mean ((n+1)%2) 0) (shortDegree (n+1)) (rate (n+1)) := by sorry
theorem cyclic_rows (n : Nat) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) :
    let a := CyclicLimits.degree (freeDomain n) (freeDomain n) (trivialProjection n)
    let b := CyclicLimits.degree (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)
    let c := CyclicLimits.degree (shortDomain n) (freeDomain n) (shortProjection n)
    (5/9 ≤ a ∧ (2:Rat)^n*(a-5/9) ≤ 2) ∧
    (3/4 ≤ b ∧ (2:Rat)^n*(b-3/4) ≤ 2) ∧
    (3/4 ≤ c ∧ (2:Rat)^n*(c-3/4) ≤ 2) := by sorry
end
end Dicyclic.SpecialCases
namespace Dicyclic.MultiplicityCases
set_option Elab.async false
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.OrderTypes Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.SubgroupLimits Dicyclic.SpecialCases Dicyclic.Tails Dicyclic.MomentLaw
variable {n d : Nat}
noncomputable def coordsDomain (n d : Nat) := prodDomain (vectors (finDom 4) n) (vectors (finDom 2) d)
theorem coords_exp (n d : Nat) : ExpFour (Coordinates n d) := by sorry
def zeroProjection (n d : Nat) : Projection (0 : Coordinates n d) (Coordinates n d) where
  map := id
  surj x := ⟨x,rfl⟩
  plus _ _ := rfl
  kernel _ := ⟨fun a => .inl a, fun a => a.elim id id⟩
def extract (i : Fin (d+1)) (x : Coordinates n (d+1)) : Fin 2 × Coordinates n d := (x.2 i,x.1,fun j => x.2 (SpecialCases.swap i j.succ))
theorem extract_inj (i : Fin (d+1)) : Function.Injective (extract (n:=n) i) := by sorry
theorem extract_surj (i : Fin (d+1)) : Function.Surjective (extract (n:=n) i) := by sorry
theorem extract_zero (i : Fin (d+1)) : extract i (0:Coordinates n (d+1)) = 0 := by sorry
theorem extract_plus (i : Fin (d+1)) (x y : Coordinates n (d+1)) : extract i (x+y) = extract i x + extract i y := by sorry
variable {n d : Nat}
theorem short_case {z : Coordinates n (d+1)} (hz : z+z=0) (hn : z.2 ≠ 0) : Nonempty (Projection z (Coordinates n d)) := by sorry
def merge (x : Coordinates n 1) (v : Fin d → Fin 2) : Coordinates n (d+1) := (x.1,consFin (x.2 0,v))
theorem merge_zero (x : Coordinates n 1) (v : Fin d → Fin 2) : merge x v = 0 ↔ x=0 ∧ v=0 := by sorry
theorem long_case {z : Coordinates (n+1) d} (hz : z+z=0) (hn : z.1 ≠ 0) (h0 : z.2=0) : Nonempty (Projection z (Coordinates n (d+1))) := by sorry
variable {A B : Type} [IntModule A] [IntModule B] {n d : Nat}
theorem transfer {z : A} (p : Projection z B) (q : Projection z (Coordinates n d)) : OfType B n d := by sorry
theorem classification {z : Coordinates n d} (p : Projection z B) (hz : z+z=0) (hn : z ≠ 0) : (z.2 ≠ 0 → 0 < d ∧ OfType B n (d-1)) ∧ (z.2 = 0 → 0 < n ∧ OfType B (n-1) (d+1)) := by sorry
theorem zero_type (p : Projection (0:Coordinates n d) B) : OfType B n d := by sorry
noncomputable def modelDegree (n m : Nat) := SubgroupLimits.degree (coordsDomain n m) (coordsDomain n m) (zeroProjection n m)
theorem model_family : SubgroupLimits.Family modelDegree := by sorry
theorem all_three (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) : Three (fun n m => 1-modelDegree n m) := by sorry
theorem all_parities (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (m : Nat) : Regular (fun n => modelDegree n m) ↔ m%2 = 1 := by sorry
theorem multiplicities {A B : Type} [IntModule A] [IntModule B] {z : A} {n d : Nat} (p : Projection z B) (ha : OfType A n d) (hz : z+z=0) (hn : z ≠ 0) : (0 < d ∧ OfType B n (d-1)) ∨ (0 < n ∧ OfType B (n-1) (d+1)) := by sorry
end Dicyclic.MultiplicityCases
