module

public import FoundationsB

@[expose] public section
section -- FlagMoments

/-! The marked-space count in the Gaussian moment calculation.
All subspaces are actual subgroup predicates in the free exponent-four cover.
The final count of lifts is conditional on fixed lower and upper flags. -/
namespace Dicyclic.FlagMoments
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A]
variable {E T S U V U' V' : A → Prop} {n m t a b c h : Nat}

theorem symmetry (kn : t ≤ n) : gauss n (n-t) = gauss n t := by
  induction n generalizing t with
  | zero => rw [show t=0 by omega]
  | succ n ih =>
    cases t with
    | zero =>
      rw [Nat.sub_zero]
      apply Nat.eq_of_mul_eq_mul_right (two_lt n)
      have hi := ih (Nat.zero_le n)
      rw [Nat.sub_zero,gauss] at hi
      rw [(gaussian_rules n n (Nat.le_refl _)).1,hi,gauss]
    | succ t =>
      rw [Nat.add_sub_add_right]
      apply Nat.eq_of_mul_eq_mul_right (two_lt t)
      have hh := (gaussian_rules n (n-t) (Nat.sub_le _ _)).2
      rw [show n+1-(n-t)=t+1 by omega, ih (by omega : t ≤ n)] at hh
      rw [(gaussian_rules n t (by omega)).1,hh]

theorem gauss_impossible (hn : n<t) : gauss n t = 0 := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    cases n with
    | zero => simp [gauss]
    | succ n => rw [gauss,Nat.add_sub_cancel,ih (by omega)];simp

theorem choose (d : Domain A) (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (me : sz d E = 2^m) (ns : sz d S = 2^(m+n)) (a : Nat) :
    sz (predicates d) (subs d E S (2^(m+a))) = gauss n a := by
  by_cases ha : a ≤ n
  · have hh := subspace_count d e s ws es ha (by rw [me,ns,Nat.pow_add,Nat.mul_comm])
    rwa [me,← Nat.pow_add,Nat.add_comm a] at hh
  rw [gauss_impossible (by omega : n < a)]
  apply zero_all
  intro V
  apply ite_eq_right
  intro hv
  have hx := sz_mono (d:=d) hv.2.2.1
  rw [ns,hv.2.2.2] at hx
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx
  omega

def marks (d : Domain A) (E : A → Prop) (r t : Nat) (S : A → Prop) :=
  t ≤ r ∧ subs d E W (2^(r-t)) S

/-- For any T in W, the count of marks through T is the Gaussian
binomial with upper argument the codimension of T in W. -/
theorem marks_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (marks d E (m+n) t) = gauss n t := by
  by_cases ht : t ≤ n
  · have hm : marks d E (m+n) t = subs d E W (2^(m+(n-t))) := by
      funext S
      unfold marks
      rw [show m+n-t=m+(n-t) by omega]
      exact propext (and_iff_right (by omega))
    rw [hm, choose d e wbase we (fun _ h => h) me nr, symmetry ht]
  · rw [gauss_impossible (by omega : n < t)]
    apply zero_all
    intro S
    apply ite_eq_right
    intro hS
    have h0 := sz_mono (d:=d) hS.2.2.1
    rw [me,hS.2.2.2.2] at h0
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h0
    have ht0 := hS.1
    omega

theorem marks_through (d : Domain A) (u : Base T) (wt : ∀ x, T x → W x)
    (et : ∀ x, E x → T x) (mt : sz d T = 2^m)
    (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (fun S => marks d E (m+n) t S ∧ ∀ x, T x → S x) = gauss n t := by
  rw [← marks_count d u wt mt nr]
  congr 1
  funext S
  exact propext ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,fun x hx => h.2.2.1 x (et x hx),h.2.2.2⟩,h.2.2.1⟩⟩

def upperTriples (d : Domain A) (E : A → Prop) (m n t a b : Nat) :=
  (predicates d).sum (fun S => if marks d E (m+n) t S then
    sz (predicates d) (subs d E S (2^(m+a))) *
    sz (predicates d) (subs d E S (2^(m+b))) else 0)

/-- Numerator of (13) after fixing the two upper dimensions m+a and m+b.
The t>n and non-inclusion cases contribute zero. -/
theorem upper_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    upperTriples d E m n t a b = gauss n t * (gauss (n-t) a * gauss (n-t) b) := by
  rw [← marks_count d e we me nr t]
  unfold upperTriples sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro S
  by_cases hs : marks d E (m+n) t S
  · have hm := sz_mono (d:=d) hs.2.2.1
    rw [hs.2.2.2.2,me] at hm
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hm
    have hS : sz d S = 2^(m+(n-t)) := by rw [hs.2.2.2.2, show m+n-t=m+(n-t) by omega]
    have f := choose d e hs.2.1 hs.2.2.1 hs.2.2.2.1 me hS
    rw [ite_eq_left hs,ind,ite_eq_left hs,Nat.one_mul,← f a,← f b]
    rfl
  · simp [ind,hs]


theorem upper_mean (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    (upperTriples d E m n t a b : Rat) /
      ((sz (predicates d) (subs d E W (2^(m+a))) : Rat) *
       (sz (predicates d) (subs d E W (2^(m+b))) : Rat)) =
      (gauss n t : Rat) * ((gauss (n-t) a : Rat) / gauss n a) *
        ((gauss (n-t) b : Rat) / gauss n b) := by
  have f := choose d e wbase we (fun _ h => h) me nr
  rw [upper_count d e we me nr,f a,f b,Rat.natCast_mul,Rat.natCast_mul]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem extension (d : Domain A) (u : Base T) (uw : ∀ x, T x → W x)
    {z w : A} (wz : W z) (hz : ¬ T z) (ww : W w) :
    ∃ f : A → A, LinearOn W f ∧ (∀ x, T x → f x=0) ∧ f z=w := by
  let g := fun x : A => if T x then 0 else w
  have keep {x : A} (hx : T (x-z)) : ¬ T x :=
    fun h => outside u hz x h hx
  have h : LinearOn (adjoin T z) g := by
    constructor
    · intro x _
      unfold g
      split
      · exact wbase.zero
      · exact ww
    · rintro x y (hx|hx) (hy|hy)
      · simp [g,hx,hy,u.plus hx hy,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=x+(y-z) by grind];exact u.plus hx hy
        simp [g,hx,keep hy,keep he,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=(x-z)+y by grind];exact u.plus hx hy
        simp [g,hy,keep hx,keep he,AddCommMonoid.add_zero]
      · have he := u.plus hx hy
        unfold W at wz ww
        rw [show x-z+(y-z)=x+y by grind] at he
        simp [g,keep hx,keep hy,he,ww]
  have wi : ∀ x, adjoin T z x → W x := by
    rintro x (hx|hx)
    · exact uw x hx
    · have := wbase.plus (uw _ hx) wz
      rwa [show x-z+z=x by grind] at this
  obtain ⟨f,lf,_,hf⟩ := linear_extension d (adjoin_base u (show T (z+z) by rw [wz];exact u.zero))
    wbase wi (fun _ a => a) (fun _ _ => True) (by intros; trivial)
    (fun _ _ => ⟨0,wbase.zero,trivial⟩) g h (by intros;trivial)
  refine ⟨f,lf,fun x hx => ?_,?_⟩
  · rw [hf x (.inl hx)]
    exact ite_eq_left hx
  · rw [hf z (.inr (by rw [show z-z=0 by grind];exact u.zero))]
    exact ite_eq_right hz

def vanishes (S T : A → Prop) (K : Fiber U' V') (H : Fiber U V) :=
  ∀ x, T x → S (diff H.val K.val x)

theorem diff_contains (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (K : Fiber U' V') (H : Fiber U V) :
    (∀ x, soc (SumMem H.val K.val) x → S x) ↔ vanishes S (meet U U') K H := by
  have hk : ∀ z, kernelSum H.val K.val z → S z := by
    unfold kernelSum
    rw [H.property.2.2,K.property.2.2]
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact s.plus (vs _ hx) (v's _ hy)
  have he : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  constructor
  · intro h x hx
    apply h
    rw [sum_image H.property.1 K.property.1,he]
    refine ⟨x,hx,?_⟩
    rw [show diff H.val K.val x-diff H.val K.val x=0 by grind]
    exact ((soc_base H.property.1).join (soc_base K.property.1)).zero
  · intro h z hz
    rw [sum_image H.property.1 K.property.1,he] at hz
    obtain ⟨x,hx,k⟩ := hz
    have hh := s.plus (hk _ k) (h _ hx)
    rwa [show z-diff H.val K.val x+diff H.val K.val x=z by grind] at hh


theorem vanish_adjoin (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) {z : A} (zj : meet U U' z)
    (K : Fiber U' V') (H : Fiber U V) :
    vanishes S (adjoin T z) K H ↔ vanishes S T K H ∧ S (diff H.val K.val z) := by
  constructor
  · exact fun h => ⟨fun x hx => h x (.inl hx),h z (.inr (by rw [show z-z=0 by grind];exact u.zero))⟩
  rintro ⟨h,he⟩ x (hx|hx)
  · exact h _ hx
  have hm : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  have hp := Flags.diff_add H.property.1 K.property.1
    (show common H.val K.val (x-z) by rw [hm];exact tj _ hx)
    (show common H.val K.val z by rw [hm];exact zj)
  unfold kernelSum at hp
  rw [H.property.2.2,K.property.2.2,show x-z+z=x by grind] at hp
  obtain ⟨a,b,ha,hb,hp⟩ := hp
  have hxy := s.minus (s.plus (h _ hx) he) (s.plus (vs _ ha) (v's _ hb))
  rw [show a+b=diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x by grind] at hxy
  rwa [show diff H.val K.val (x-z)+diff H.val K.val z-
    (diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x)=diff H.val K.val x by grind] at hxy

theorem translate_vanish (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z w : A} (zj : meet U U' z) (hz : ¬ T z) (ww : W w)
    (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)) =
      sz hs (vanishes S (adjoin T z) K) := by
  obtain ⟨f,lf,ft,fz⟩ := extension d u (fun x hx => wj _ (tj x hx)) (wj _ zj) hz ww
  unfold sz
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (ind (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)))]
  apply hs.congr
  intro H
  have he (x : A) (hx : U x) :
      S (diff (shift four lf H).val K.val x-f x) ↔ S (diff H.val K.val x) := by
    have h := vs _ (section_change four lf H hx)
    rw [show liftOf (shift four lf H).val x-liftOf H.val x-f x =
        diff (shift four lf H).val K.val x-f x-diff H.val K.val x by unfold diff; grind] at h
    generalize diff (shift four lf H).val K.val x-f x=a at *
    generalize diff H.val K.val x=b at *
    constructor
    · intro ha
      have := s.minus ha h
      rwa [show a-(a-b)=b by grind] at this
    · intro hb
      have := s.plus h hb
      rwa [show a-b+b=a by grind] at this
  have hh : vanishes S T K (shift four lf H) ↔ vanishes S T K H := by
    have eq (x : A) (hx : T x) : S (diff (shift four lf H).val K.val x) ↔
        S (diff H.val K.val x) := by
      have ee := he x (tj x hx).1
      rwa [ft _ hx,show diff (shift four lf H).val K.val x-0=diff (shift four lf H).val K.val x by grind] at ee
    exact ⟨fun h x hx => (eq x hx).mp (h x hx),fun h x hx => (eq x hx).mpr (h x hx)⟩
  have hz' := he _ zj.1
  rw [fz] at hz'
  simp only [ind,hh,hz',vanish_adjoin s vs v's u tj zj]


theorem count_step (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z : A} (zj : meet U U' z) (hz : ¬ T z) (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (vanishes S (adjoin T z) K) * sz d W =
      sz hs (vanishes S T K) * sz d S := by
  let F := fun w (H : Fiber U V) =>
    if W w then ind (fun L : Fiber U V => vanishes S T K L ∧ S (diff L.val K.val z-w)) H else 0
  have hw (w : A) : hs.sum (F w) =
      sz hs (vanishes S (adjoin T z) K) * ind W w := by
    by_cases ww : W w
    · simp only [F,ww,ite_true,ind,Nat.mul_one]
      exact translate_vanish d four s vs v's u tj wj zj hz ww K hs
    · simp [F,ind,ww,Domain.const]
  have hH (H : Fiber U V) : d.sum (fun w => F w H) = ind (vanishes S T K) H * sz d S := by
    by_cases hv : vanishes S T K H
    · rw [ind,ite_eq_left hv,Nat.one_mul]
      let a := diff H.val K.val z
      have wa : W a := by
        apply Flags.diff_mem
        unfold common
        rw [H.property.2.1,K.property.2.1]
        exact zj
      refine Eq.trans ?_ (translate_sz d S a)
      apply d.congr
      intro w
      have he : S (a-w) ↔ S (w-a) := by
        constructor <;> intro hx <;> have := s.neg hx
        · rwa [show -(a-w)=w-a by grind] at this
        · rwa [show -(w-a)=a-w by grind] at this
      have hm : S (w-a) → W w := by
        intro hh
        have := wbase.plus (ws _ hh) wa
        rwa [show w-a+a=w by grind] at this
      by_cases hwa : S (w-a)
      · have hh := he.mpr hwa
        simp only [F,ind,hm hwa,ite_true,and_iff_right hv,hwa]
        exact ite_eq_left hh
      · have hh := mt he.mp hwa
        simp only [F,ind,and_iff_right hv,hwa,ite_false]
        split
        · rfl
        · rfl
    · simp [F,ind,hv,Domain.const]
  have hswap := d.swap hs F
  simp only [hw,hH,Domain.mulLeft,Domain.mulRight] at hswap
  exact hswap

/-- For fixed flags the number of lifts yielding a sum inside S has
proportion 1/2^(t*h), where h is the dimension of the common lower space. -/
theorem conditional_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K : Fiber U' V') (hs : Domain (Fiber U V))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x) * 2^(t*h) = hs.card := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have j := meet_base u v
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (Flags.flag four H₀.property.1 x he).2
  have aux (l : List A) :
      ∃ T : A → Prop, Base T ∧ (∀ x, T x → meet U U' x) ∧
        (∀ x, x ∈ l → meet U U' x → T x) ∧
        ∃ b, sz d T = 2^b ∧ sz hs (vanishes S T K) * 2^(t*b) = hs.card := by
    induction l with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl; exact j.zero,
        by simp,0,sz_one _ _,?_⟩
      have he : vanishes S (fun x => x=0) K = fun _ : Fiber U V => True := by
        funext H
        apply propext
        refine iff_true_intro ?_
        rintro _ rfl
        have hc : common H.val K.val 0 := ⟨(dbl_base H.property.1).zero,(dbl_base K.property.1).zero⟩
        have hx := Flags.diff_add H.property.1 K.property.1 hc hc
        rw [show (0:A)+0=0 by grind,show diff H.val K.val 0 + diff H.val K.val 0 -
             diff H.val K.val 0 = diff H.val K.val 0 by grind] at hx
        unfold kernelSum at hx
        rw [H.property.2.2,K.property.2.2] at hx
        obtain ⟨a,b,ha,hb,he⟩ := hx
        rw [← he]
        exact s.plus (vs _ ha) (v's _ hb)
      rw [he,sz_full,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    | cons z l ih =>
      obtain ⟨T,u,tj,all,b,hb,he⟩ := ih
      by_cases hz : meet U U' z ∧ ¬ T z
      · have wz := wj z hz.1
        refine ⟨adjoin T z,adjoin_base u (by rw [wz];exact u.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact tj _ hx
          · have he := j.plus (tj _ hx) hz.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact u.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d u hz.2,hb,Nat.pow_succ,Nat.mul_comm]
        · have hc := count_step d four s ws vs v's u tj wj hz.1 hz.2 K hs
          rw [ht,← Nat.mul_assoc] at hc
          have hp := Nat.eq_of_mul_eq_mul_right (sz_pos (d:=d) _ s.zero) hc
          rw [Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm _ (2^t),← Nat.mul_assoc,hp,he]
      · refine ⟨T,u,tj,?_,b,hb,he⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => hz ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨T,_,tj,all,b,hb,he⟩ := aux d.items
  rw [show T = meet U U' from funext fun x => propext ⟨tj x,all x (d.complete x)⟩] at hb he
  rw [hj,pow_inj] at hb
  rw [hb,← show (fun H : Fiber U V => ∀ x, soc (SumMem H.val K.val) x → S x) =
      vanishes S (meet U U') K from funext fun _ => propext (diff_contains s vs v's K _)] at *
  exact he


theorem pair_lift_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) *
      2^(t*h) = ks.card * hs.card := by
  rw [← Domain.mulRight,← ks.const hs.card]
  exact ks.congr fun K => conditional_count d four s ws vs v's H₀ K hs hj ht

theorem conditional_probability (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K₀ : Fiber U' V') (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    (ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) : Rat) /
      ((ks.card * hs.card : Nat) : Rat) = 1 / ((2^(t*h) : Nat) : Rat) := by
  have hp := Rat.natCast_pos.mpr (Nat.mul_pos (positive ks K₀) (positive hs H₀))
  have hq := Rat.natCast_pos.mpr (Nat.two_pow_pos (t*h))
  have e := congrArg (fun n : Nat => (n:Rat)) (pair_lift_count d four s ws vs v's H₀ hs ks hj ht)
  rw [Rat.natCast_mul] at e
  rw [Rat.div_def,Rat.div_def]
  have h1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hq)
  grind

end
end Dicyclic.FlagMoments

end
section -- MomentTail

/-!
Uniform Gaussian moment estimate. The count for one fixed superspace
gives a two-dimensional tilted weight. Splitting the tilt into the
two nearest integers gives an integral bound with coefficient 3/4
uniform in the ambient rank and the order of the moment.
-/
namespace Dicyclic.MomentTail

set_option maxHeartbeats 600000
open Dicyclic.InternalBounds Dicyclic.Flags

/-- For a fixed codimension t superspace containing the forced m-space,
a=c-m is the free dimension of V and b is the dimension of U.
The weight includes all lifts and all coset choices. -/
def cellT (n m t a b : Nat) :=
  if a ≤ n-t ∧ b ≤ m+a then
    gauss (n-t) a * gauss (m+a) b * 2^(b*(n-a)+(n+m-b)+(n-a))
  else 0

def count (n m t : Nat) :=
  if t ≤ n then totalTo (fun a => totalTo (cellT n m t a) (n+m)) n else 0

def marked (n m t : Nat) :=
  if t ≤ n then gauss n t * count n m t * count n m t else 0

def weightPow (n m t a b : Nat) :=
  a*(n-t-a) + b*(m+a-b) + (b*(n-a)+(n+m-b)+(n-a))

theorem cell_bound {n m t a b : Nat} (ha : a ≤ n-t) (hb : b ≤ m+a) :
    2^weightPow n m t a b ≤ cellT n m t a b ∧
    cellT n m t a b ≤ 16*2^weightPow n m t a b := by
  rw [cellT,ite_eq_left (And.intro ha hb),weightPow,Nat.pow_add,Nat.pow_add]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (lower_gauss ha) (lower_gauss hb))
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (upper_gauss ha) (upper_gauss hb)))
    exact Nat.le_of_eq (by grind)

theorem exact_weight {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) :
    weightPow n m t a b + a*t = (a+1)*(n-a) + (b+1)*(n+m-b) := by
  have h1 : a*(n-t-a) + a*t = a*(n-a) := by rw [← Nat.mul_add,show n-t-a+t=n-a by omega]
  have h2 : b*(m+a-b)+b*(n-a) = b*(n+m-b) := by rw [← Nat.mul_add,show m+a-b+(n-a)=n+m-b by omega]
  unfold weightPow
  rw [Nat.add_mul a, Nat.add_mul b,Nat.one_mul,Nat.one_mul]
  omega

theorem split_tilt {n m t a b : Nat} (ht : t ≤ n) (ha : a ≤ n-t) (hb : b ≤ m+a) :
    weightPow n m t a b ≤
      (t+(t/2)*m) + (a+1)*(n-(t-t/2)-a) + (b+1)*(n+m-t/2-b) := by
  have he := exact_weight ht ha hb
  have h1 : (a+1)*(n-(t-t/2)-a)+(a+1)*(t-t/2) = (a+1)*(n-a) := by
    rw [← Nat.mul_add,show n-(t-t/2)-a+(t-t/2) = n-a by omega]
  have h2 : (b+1)*(n+m-t/2-b)+(b+1)*(t/2) = (b+1)*(n+m-b) := by
    rw [← Nat.mul_add,show n+m-t/2-b+t/2 = n+m-b by omega]
  have h3 : a*(t-t/2)+a*(t/2) = a*t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 := Nat.mul_le_mul_right (t/2) hb
  rw [Nat.add_mul,Nat.mul_comm m] at h4
  rw [Nat.add_mul a (1:Nat) (t-t/2), Nat.one_mul] at h1
  rw [Nat.add_mul b (1:Nat) (t/2), Nat.one_mul] at h2
  omega

theorem dominated (n m t a b : Nat) (ht : t ≤ n) :
    cellT n m t a b ≤ 16 * 2^(t+t/2*m) * bump 1 (n-(t-t/2)) a * bump 1 (n+m-t/2) b := by
  by_cases h : a ≤ n-t ∧ b ≤ m+a
  · apply Nat.le_trans (cell_bound h.1 h.2).2
    unfold bump
    rw [Nat.mul_assoc, Nat.mul_assoc 16, ← Nat.pow_add, ← Nat.pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (show 0 < 2 by decide)
    have := split_tilt ht h.1 h.2
    omega
  · rw [cellT,ite_eq_right h];exact Nat.zero_le _


theorem trim {r n : Nat} {f : Nat → Nat} (h : r ≤ n)
    (hf : ∀ i, r < i → f i = 0) : totalTo f n = totalTo f r := by
  induction h with
  | refl => rfl
  | @step j hj ih =>
    rw [totalTo,hf (j+1) (Nat.lt_succ_of_le hj),Nat.add_zero,ih]

theorem trimmed (n m t : Nat) (ht : t ≤ n) :
    count n m t =
      totalTo (fun a => totalTo (cellT n m t a) (n+m-t/2)) (n-(t-t/2)) := by
  rw [count,ite_eq_left ht]
  have h1 (a : Nat) (ha : n-(t-t/2) < a) : totalTo (cellT n m t a) (n+m) = 0 :=
    total_zero fun b _ => by rw [cellT,ite_eq_right (by omega)]
  rw [trim (Nat.sub_le _ _) h1]
  apply total_eq; intro a _
  exact trim (Nat.sub_le _ _) (fun b hb => by rw [cellT,ite_eq_right (by omega)])

def tilt (n m t : Nat) :=
  t+t/2*m + center (n-(t-t/2)+1) + center (n+m-t/2+1)

theorem count_bound (n m t : Nat) (ht : t ≤ n) : count n m t ≤ 256*2^tilt n m t := by
  rw [trimmed _ _ _ ht]
  let r0 := n-(t-t/2)
  let r1 := n+m-t/2
  let d := 16*2^(t+t/2*m)
  have h (a : Nat) : totalTo (cellT n m t a) r1 ≤
      (d * (4*2^center (r1+1))) * bump 1 r0 a := by
    have h1 : totalTo (cellT n m t a) r1 ≤
        (d*bump 1 r0 a)*totalTo (bump 1 r1) r1 := by
      rw [← total_mul]
      exact total_le fun b _ => dominated n m t a b ht
    apply Nat.le_trans h1
    rw [Nat.mul_right_comm d]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bump_sum 1 r1 (Nat.le_refl _)))
  apply Nat.le_trans (total_le fun a _ => h a)
  rw [total_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (bump_sum 1 r0 (Nat.le_refl _)))
  unfold d r0 r1 tilt
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.le_of_eq (by grind)

def basePow (n m : Nat) := center (n+1)+center (n+m+1)

theorem count_lower (n m : Nat) : 2^basePow n m ≤ count n m 0 := by
  let a := n/2
  let b := (n+m)/2
  have ha : a ≤ n-0 := by unfold a;omega
  have hb : b ≤ m+a := by unfold a b;omega
  have he := (cell_bound (t := 0) ha hb).1
  have hz := exact_weight (t := 0) (Nat.zero_le n) ha hb
  rw [Nat.mul_zero,Nat.add_zero] at hz
  have hpow : 2^weightPow n m 0 a b = 2^basePow n m := by
    rw [hz, Nat.pow_add, basePow,Nat.pow_add]
    exact congr (congrArg Nat.mul (bump_peak 1 n (Nat.le_refl _)))
      (bump_peak 1 (n+m) (Nat.le_refl _))
  rw [← hpow,count,ite_eq_left (Nat.zero_le n)]
  apply Nat.le_trans he
  apply Nat.le_trans (total_term _ (show b ≤ n+m by unfold b;omega))
  exact total_term (fun a => totalTo (cellT n m 0 a) (n+m)) (show a ≤ n by omega)


theorem shift (n a : Nat) (h : a ≤ n) :
    4*center (n-a+1)+2*a*(n+1) ≤ 4*center (n+1)+a*a+3 := by
  have he : (n-a+1)^2+2*a*(n+1) = (n+1)^2+a*a := by
    have h1 : n+1 = n-a+1 + a := by omega
    rw [h1]
    grind
  unfold center
  omega

theorem half_square (t : Nat) :
    2*((t-t/2)*(t-t/2)) + 2*(t/2*(t/2)) ≤ t*t+1 := by
  have h : t=t/2+t/2 ∨ t=t/2+t/2+1 := by omega
  generalize t/2=b at *
  rcases h with h|h
  · rw [show t-b=b by omega,h];grind
  · rw [show t-b=b+1 by omega,h];grind

/-- Split the linear tilt into the two nearest integers, recovering
the coefficient 3/4 with no loss depending on n. -/
theorem exponent (n m t : Nat) (ht : t ≤ n) :
    t*(n-t)+2*tilt n m t + 3*t*t/4 ≤ 2*basePow n m + (m+4)*(t+1) := by
  let a := t-t/2
  let b := t/2
  have h1 := shift n a (by unfold a;omega)
  have h2 := shift (n+m) b (by unfold b;omega)
  have h3 : a*a*2+b*b*2 ≤ t*t+1 := by
    rw [Nat.mul_comm _ 2,Nat.mul_comm (b*b) 2]
    exact half_square t
  have h4 : a+b=t := by unfold a b;omega
  have h5 : 2*a*(n+1) + 2*b*(n+m+1) = 2*(t*n+t+b*m) := by
    rw [←h4];grind
  have h6 : b*m ≤ m*t := by
    rw [Nat.mul_comm];exact Nat.mul_le_mul_left m (by omega)
  have h7 : t*(n-t) + t*t = t*n := by rw [← Nat.mul_add,Nat.sub_add_cancel ht]
  unfold tilt basePow
  change t*(n-t)+2*(t+b*m+center (n-a+1)+center (n+m-b+1)) + 3*t*t/4 ≤ _
  rw [Nat.mul_assoc 3 t t,Nat.add_mul m,Nat.mul_succ m,Nat.mul_succ 4]
  omega

theorem marked_bound (n m t : Nat) :
    marked n m t * 2^(3*t*t/4) ≤
    262144 * 2^((m+4)*(t+1)) * (count n m 0 * count n m 0) := by
  unfold marked
  split
  next ht =>
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (upper_gauss ht) (count_bound n m t ht))
      (count_bound n m t ht)
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (exponent n m t ht)
    have h3 := Nat.mul_le_mul (count_lower n m) (count_lower n m)
    apply Nat.le_trans (Nat.mul_le_mul_right _ h1)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ h3)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.mul_comm 2 (tilt n m t),
      Nat.mul_comm 2 (basePow n m),Nat.pow_mul 2 (tilt n m t),Nat.pow_mul 2 (basePow n m)] at h2
    have h4 := Nat.mul_le_mul_left 262144 h2
    grind
  next => rw [Nat.zero_mul];exact Nat.zero_le _


def denom (n m : Nat) : Rat := ((count n m 0 * count n m 0 : Nat) : Rat)

def envelope (n m t : Nat) : Rat := (marked n m t : Rat) / denom n m

theorem denom_pos (n m : Nat) : 0 < denom n m := by
  have h : 0 < count n m 0 := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (count_lower n m)
  exact Rat.natCast_pos.mpr (Nat.mul_pos h h)

theorem envelope_zero (n m : Nat) : envelope n m 0 = 1 := by
  unfold envelope marked
  rw [ite_eq_left (Nat.zero_le _),show gauss n 0 = 1 by simp [gauss],Nat.one_mul]
  change denom n m / denom n m = 1
  rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (denom_pos _ _))]

theorem envelope_bound (n m t : Nat) :
    envelope n m t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) := by
  have h := Rat.natCast_le_natCast.mpr (marked_bound n m t)
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_pow,
    Rat.natCast_ofNat,Rat.natCast_ofNat] at h
  apply Rat.le_of_mul_le_mul_right _ (denom_pos n m)
  rw [Rat.mul_assoc,Rat.mul_comm _ (denom n m), ← Rat.mul_assoc, envelope,
    Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact h

/-- Dropping the lift condition only increases the count of marked pairs.
The hypothesis deals solely with a finite counting inequality. -/
def Counted (μ : MomentLaw.Law) (n m : Nat) :=
  ∀ t, μ.M t * denom n m ≤ (marked n m t : Rat)

theorem upper {μ : MomentLaw.Law} {n m : Nat} (h : Counted μ n m) (t : Nat) :
    μ.M t ≤ envelope n m t := by
  apply Rat.le_of_mul_le_mul_right _ (denom_pos n m)
  rw [envelope, Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact h t

theorem growth {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat}
    (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Growth μ := by
  refine ⟨262144,m+4,by decide +kernel,fun i t => ?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (upper (h i) t)
      (Rat.le_of_lt (Rat.pow_pos (by decide +kernel)))) (envelope_bound _ _ _)

theorem tail {μ : Nat → MomentLaw.Law} {N : Nat → Nat} {m : Nat}
    (h : ∀ i, Counted (μ i) (N i) m) : MomentLaw.Small μ :=
  MomentLaw.decays (growth h)

open MomentLaw

theorem determinacy {μ ν : Nat → Law} {N N' : Nat → Nat} {m : Nat}
    (ha : ∀ i, Counted (μ i) (N i) m) (hb : ∀ i, Counted (ν i) (N' i) m)
    (ma : ∀ t, Regular (fun n => (μ n).M t))
    (mb : ∀ t, Regular (fun n => (ν n).M t))
    (equal : ∀ t, cut (fun n => (μ n).M t) = cut (fun n => (ν n).M t)) :
    ∀ k, Regular (fun n => (μ n).prob k) ∧ Regular (fun n => (ν n).prob k) ∧
      cut (fun n => (μ n).prob k) = cut (fun n => (ν n).prob k) :=
  uniqueness (growth ha) (growth hb) ma mb equal


end Dicyclic.MomentTail

end
section -- NullLaw

/-! The distribution of the common part in the forced subspace. Conditional
sampling of two arbitrary lower spaces and a single unconditioned matrix
are compared for every subset of possible nullities. -/
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {X Y X' Y' : Type}

def both (p : X → Prop) (q : Y → Prop) (a : X × Y) := p a.1 ∧ q a.2

theorem product_size (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) :
    sz (prodDomain d e) (both p q) = sz d p * sz e q := by
  unfold sz
  rw [product_sum d e,← d.mulRight]
  apply d.congr
  intro x
  rw [← e.mulLeft]
  apply e.congr
  intro y
  by_cases hx : p x <;> by_cases hy : q y <;> simp [ind,both,hx,hy]

def joint (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : Rat :=
  RelativeFlags.prob (prodDomain d e) (both p q) (fun a => f a.1 a.2)

theorem ratio_cancel (m n k : Nat) (hk : 0 < k) :
    ((m*k:Nat):Rat)/((n*k:Nat):Rat) = (m:Rat)/n := by
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))
  grind

theorem product_error (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (f : X → Y → Prop) :
    Close (joint d e p q f) (joint d e (fun _ => True) (fun _ => True) f)
      ((sz d (fun x => ¬ p x) : Rat)/d.card + (sz e (fun y => ¬ q y) : Rat)/e.card) := by
  have hv := Nat.lt_of_lt_of_le hp (sz_le d p)
  have h := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) q) (t := both p q) (fun _ h => ⟨trivial,h.2⟩)
    (by rw [product_size]; exact Nat.mul_pos hp hq) (fun a => f a.1 a.2)
  have h' := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) (fun _ => True)) (t := both (fun _ => True) q)
    (fun _ _ => ⟨trivial,trivial⟩)
    (by rw [product_size,sz_full]; exact Nat.mul_pos hv hq) (fun a => f a.1 a.2)
  have b : (fun a : X × Y => both (fun _ => True) q a ∧ ¬ both p q a) =
      both (fun x => ¬ p x) q := by
    funext a
    unfold both
    grind
  have b' : (fun a : X × Y => both (fun _ => True) (fun _ => True) a ∧
      ¬ both (fun _ => True) q a) = both (fun _ => True) (fun y => ¬q y) := by
    funext a
    simp [both]
  dsimp only at h h'
  rw [b,product_size,product_size,sz_full,ratio_cancel _ _ _ hq] at h
  rw [b',product_size,product_size,sz_full,sz_full,Nat.mul_comm d.card,
    Nat.mul_comm d.card,ratio_cancel _ _ _ hv] at h'
  exact Close.trans h h'

theorem cross_iff {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    (i:Rat)/u = (j:Rat)/v ↔ i*v=j*u := by
  constructor
  · intro h
    have e := congrArg (fun x : Rat => x * ((u:Rat)*v)) h
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hu)),
      Rat.mul_comm (u:Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hv)),
      ← Rat.natCast_mul,← Rat.natCast_mul] at e
    exact Rat.natCast_inj.mp e
  · intro h
    exact Rat.le_antisymm (RelativeFlags.ratio_le hu hv (Nat.le_of_eq h))
      (RelativeFlags.ratio_le hv hu (Nat.le_of_eq h.symm))

theorem joint_swap (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : joint d e p q f = joint e d q p (fun y x => f x y) := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size,Nat.mul_comm (sz d p)]
  congr 2
  unfold sz
  rw [product_sum d e,product_sum e d,d.swap]
  apply e.congr
  intro y
  apply d.congr
  intro x
  simp [ind,both,and_comm]

theorem joint_map_right (d : Domain X) (e : Domain Y) (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hq' : 0 < sz e' q')
    (T : Y → Y') (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X → Y' → Prop) : joint d e p q (fun x y => f x (T y)) = joint d e' p q' f := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size]
  apply (cross_iff (Nat.mul_pos hp hq) (Nat.mul_pos hp hq')).mpr
  rw [Nat.mul_comm (sz d p),Nat.mul_comm (sz d p),← Nat.mul_assoc,← Nat.mul_assoc]
  apply congrArg (· * sz d p)
  unfold sz
  rw [product_sum d e,product_sum d e',← d.mulRight,← d.mulRight]
  apply d.congr
  intro x
  have he := (cross_iff hq hq').mp (H (f x))
  by_cases hx : p x
  · refine Eq.trans ?_ (Eq.trans he ?_)
    · apply congrArg (· * sz e' q')
      apply e.congr
      intro y
      simp [ind,both,hx]
    · apply congrArg (· * sz e q)
      apply e'.congr
      intro y
      simp [ind,both,hx]
  · simp [ind,both,hx,Domain.const]

theorem joint_map (d : Domain X) (e : Domain Y) (d' : Domain X') (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (p' : X' → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hp' : 0 < sz d' p') (hq' : 0 < sz e' q')
    (S : X → X') (T : Y → Y')
    (G : ∀ g, RelativeFlags.prob d p (fun x => g (S x)) = RelativeFlags.prob d' p' g)
    (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X' → Y' → Prop) :
    joint d e p q (fun x y => f (S x) (T y)) = joint d' e' p' q' f := by
  rw [joint_map_right d e e' p q q' hp hq hq' T H (fun x y => f (S x) y),
      joint_swap, joint_map_right e' d d' q' p p' hq' hp hp' S G (fun y x => f x y),joint_swap]


theorem bad_card (r c : Nat) :
    sz (matDomain r c) (fun M => ¬full r c M) = bad r c := by
  rw [sz,mat_sum]
  unfold bad
  apply congrArg (matrices r c)
  funext M
  by_cases h : full r c M <;> simp [ind,h]

theorem good_pos {r c : Nat} (rc : r ≤ c) :
    0 < sz (matDomain r c) (full r c) := by
  have e := sz_remove (matDomain r c) (q := full r c) (p := fun _ => True) (fun _ _ => trivial)
  simp only [sz_full,mat_card,true_and,bad_card] at e
  have := full_positive _ _ rc
  omega

theorem ker_power (r c : Nat) (M : Mat r c) : ∃ j ≤ c, kerSize r c M = 2^j := by
  induction c with
  | zero => exact ⟨0,Nat.le_refl _,by simp [kerSize,vectors,act]⟩
  | succ c ih =>
    obtain ⟨j,hj,he⟩ := ih M.2
    unfold kerSize at *
    rw [vectors]
    simp only [act,Bool.false_eq_true,ite_false,ite_true,eq_iff,he]
    by_cases h : spans r c M.2 M.1
    · obtain ⟨y,hy⟩ := h
      have et := vectors_translation c y
        (fun x => if act r c M.2 x = zero r then 1 else 0)
      simp only [act_add,hy,eq_iff,he] at et
      exact ⟨j+1,by omega,by rw [et,Nat.pow_succ,Nat.mul_two]⟩
    · refine ⟨j, by omega, ?_⟩
      have hn : ∀ x, act r c M.2 x ≠ M.1 := fun x hx => h ⟨x,hx⟩
      simp [hn,vectors_const]

def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)

theorem nullity_spec (r c : Nat) (M : Mat r c) :
    nullity r c M ≤ c ∧ kerSize r c M = 2 ^ nullity r c M := by
  obtain ⟨j,hj,he⟩ := ker_power r c M
  rw [nullity,he,Nat.log2_two_pow]
  exact ⟨hj,rfl⟩

def pmf (r c j : Nat) := MatrixHit.prob r c (fun M => nullity r c M = j)

theorem common_law (l k m a b : Nat) (P : Nat → Prop) :
    joint (matDomain k (m+b)) (matDomain l (m+a)) (fun _ => True) (fun _ => True)
      (fun N M => P (Nat.log2 (commonSize l k m a b M N))) =
        MatrixHit.prob (l+k) m (fun M => P (nullity (l+k) m M)) := by
  rw [joint,RelativeFlags.prob,product_size,sz_full,sz_full,mat_card,mat_card]
  rw [sz,product_sum (matDomain k (m+b)) (matDomain l (m+a))]
  simp only [ind,both,and_self,true_and,mat_sum,common_ker]
  rw [matrices_restrict_stack l k m a b
      (fun M => if P (Nat.log2 (kerSize (l+k) m M)) then 1 else 0),
    Nat.mul_comm (2^(l*a+k*b)), ← Nat.pow_add,
    show k*(m+b)+l*(m+a)=(l+k)*m+(l*a+k*b) by grind, Nat.pow_add 2 ((l+k)*m),ratio_cancel _ _ _ (Nat.two_pow_pos _)]
  rfl


open Dicyclic.InternalBounds Dicyclic.MomentLaw

theorem pmf_nn (r m j : Nat) : 0 ≤ pmf r m j := by
  rw [pmf,MatrixHit.prob]
  have hp := Rat.natCast_pos.mpr (Nat.two_pow_pos (r*m))
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.zero_mul]
  exact Rat.natCast_nonneg

theorem total_cast (f : Nat → Nat) (m : Nat) :
    sum (unsigned m) (fun j => (f j : Rat)) = (totalTo f m : Rat) := by
  induction m with
  | zero => simp [unsigned,sum,totalTo,Rat.add_zero]
  | succ m ih => rw [unsigned,sum,ih,totalTo,Rat.natCast_add,Rat.add_comm]

theorem pmf_weighted (r m : Nat) (f : Nat → Nat) :
    sum (unsigned m) (fun j => pmf r m j * (f j:Rat)) =
    (matrices r m (fun M => f (nullity r m M)) : Rat) / ((2^(r*m) : Nat):Rat) := by
  let d := matDomain r m
  let g (M : Mat r m) (j : Nat) := if j=nullity r m M then f j else 0
  have e (j : Nat) : pmf r m j * (f j:Rat) =
      (d.sum (fun M => g M j) : Rat) * (((2^(r*m) : Nat):Rat))⁻¹ := by
    rw [pmf,MatrixHit.prob,Rat.div_def,← mat_sum]
    have hg : d.sum (fun M => g M j) =
        d.sum (fun M => if nullity r m M = j then 1 else 0) * f j := by
      rw [← d.mulRight]
      apply d.congr
      intro M
      by_cases h : nullity r m M = j <;> unfold g <;> split <;> grind
    rw [hg,Rat.natCast_mul]
    unfold d
    grind
  simp only [e]
  rw [sum_right,total_cast,total_sum d g,Rat.div_def,← mat_sum]
  have he : d.sum (fun M => totalTo (g M) m) = d.sum (fun M => f (nullity r m M)) :=
    d.congr fun M => total_single f (nullity_spec _ _ M).1
  rw [he]

theorem pmf_total (r m : Nat) : sum (unsigned m) (pmf r m) = 1 := by
  have h := pmf_weighted r m (fun _ => 1)
  simp only [Rat.natCast_ofNat,Rat.mul_one,matrices_const,Nat.mul_one] at h
  rw [h,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _)))]

def law (r m : Nat) : Law := ⟨m,pmf r m,pmf_nn r m⟩

def average (r m t : Nat) (x : Int) (L : Nat) :=
  sum (unsigned m) (fun j => pmf r m j * (q (t*j) * IntersectionLimit.R (x-j) t L))

theorem regular_scale {f : Nat → Rat} (h : Regular f) {a : Rat} (ha : 0 ≤ a) :
    Regular (fun i => a * f i) := by
  intro ε he
  have hp : 0 < a+1 := by grind
  have hb : 0 < ε/(a+1) := (Rat.lt_div_iff hp).mpr (by grind)
  obtain ⟨N,hN⟩ := h (ε/(a+1)) hb
  refine ⟨N, fun i j hi hj => ?_⟩
  apply ((hN i j hi hj).scale ha).enlarge
  have := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
  grind

theorem regular_sum (s : List X) {f : X → Nat → Rat} (h : ∀ x, Regular (f x)) :
    Regular (fun i => sum s (fun x => f x i)) := by
  induction s with
  | nil => exact fun ε he => ⟨0, fun _ _ _ _ => by simp [sum,Close,Rat.zero_add,Rat.le_of_lt he]⟩
  | cons x xs ih =>
    intro ε he
    obtain ⟨N,hN⟩ := h x (ε/2) (by grind)
    obtain ⟨M,hM⟩ := ih (ε/2) (by grind)
    refine ⟨N+M,fun i j hi hj => ?_⟩
    have h1 := hN i j (by omega) (by omega)
    have h2 := hM i j (by omega) (by omega)
    simp only [sum]
    unfold Close at *
    grind

theorem average_regular (r m t : Nat) (x : Int) : Regular (average r m t x) :=
  regular_sum (unsigned m) (fun j => regular_scale
    (regular_scale (IntersectionLimit.R_regular (x-j) t) (q_nn (t*j))) (pmf_nn r m j))


theorem mat_prob {r c : Nat} (E : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (full r c) E = givenFull r c E := by
  unfold RelativeFlags.prob givenFull sz
  rw [mat_sum,mat_sum]
  simp only [and_comm]
  congr 2
  apply congrArg (matrices r c)
  funext M
  by_cases h : E M <;> by_cases h' : full r c M <;> simp [ind,h,h']

variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}

theorem sub_pos (e : Basis U c) (d : Domain A) (rc : r ≤ c) :
    0 < sz (predicates d) (subs d (fun x => x=0) U (2^(c-r))) := by
  obtain ⟨M,hM⟩ := sz_iff.mp (good_pos rc)
  exact sz_pos _ (full_kernel e d M hM rc)

def lower (d : Domain A) (U : A → Prop) (b : Nat) := subs d (fun x => x=0) U (2^b)

def commonRank (d : Domain A) (S U V : A → Prop) :=
  Nat.log2 (sz d (meet (meet U S) (meet V S)))

def commonProb (d : Domain A) (S U V : A → Prop) (i j : Nat) (E : Nat → Prop) :=
  joint (predicates d) (predicates d) (lower d U i) (lower d V j)
    (fun T T' => E (commonRank d S T T'))

/-- A bound in total variation on the actual pair of uniform lower spaces
in arbitrary ambient subspaces containing the same m-plane. No independence
of the two ambient subspaces is required. -/
theorem common_error (d : Domain A) (s : Base S) (u : Base U) (v : Base V)
    (su : ∀ x, S x → U x) (sv : ∀ x, S x → V x)
    (wu : ∀ x, U x → W x) (wv : ∀ x, V x → W x)
    (hs : sz d S = 2^m) (hu : sz d U = 2^(m+a)) (hv : sz d V = 2^(m+b))
    (hl : l ≤ m+a) (hk : k ≤ m+b) (E : Nat → Prop) :
    Close (commonProb d S U V (m+a-l) (m+b-k) E)
      (MatrixHit.prob (l+k) m (fun M => E (nullity (l+k) m M)))
      (q (m+a-l) + q (m+b-k)) := by
  obtain ⟨e⟩ := basis_exists d s (fun x h => wu x (su x h)) hs
  obtain ⟨u',hu'⟩ := basis_extend d e u su wu hu
  obtain ⟨v',hv'⟩ := basis_extend d e v sv wv hv
  let P := fun T T' => E (commonRank d S T T')
  have hmap := joint_map _ _ _ _ _ _ _ _ (good_pos hl) (good_pos hk)
    (sub_pos u' d hl) (sub_pos v' d hk) (ker u') (ker v')
    (fun g => (mat_prob _).trans (uniform_kernel u' d hl g))
    (fun g => (mat_prob _).trans (uniform_kernel v' d hk g)) P
  have h := product_error _ _ _ _ (good_pos hl) (good_pos hk)
    (fun M N => P (ker u' M) (ker v' N))
  rw [hmap,joint_swap _ _ (fun _ => True),bad_card,bad_card,mat_card,mat_card] at h
  have hh := h.enlarge (show _ ≤ q (m+a-l) + q (m+b-k) by have := bad_prob _ _ hl; have := bad_prob _ _ hk; grind)
  unfold P commonRank at hh
  simp only [common_count d e u' v' hu' hv'] at hh
  rw [common_law] at hh
  exact hh

end
end Dicyclic.NullLaw

end
section -- MarkedWeights

/-! From a free exponent-four cover with a forced elementary subgroup
to the marked moment estimate. Every summation over H and K below is
over actual subgroups, weighted by the number of possible cosets. -/
namespace Dicyclic.MarkedWeights
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open Dicyclic.FlagMoments Dicyclic.MomentTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A : Type} [IntModule A] {d : Domain A}
variable {S E H K V : A → Prop} {n m t a b : Nat}

/-- Free exponent-four cover and fixed m-plane in the socle. -/
structure Ambient (d : Domain A) (E : A → Prop) (n m : Nat) : Prop where
  four : ∀ x : A, W (x+x)
  onto : ∀ z : A, W z → ∃ x, x+x=z
  rank : sz d W = 2^(m+n)
  forced : Base E
  incl : ∀ x, E x → W x
  dim : sz d E = 2^m

def eligible (E H : A → Prop) := Base H ∧ ∀ x, E x → H x

def w (d : Domain A) (E H : A → Prop) :=
  if eligible E H then d.card / sz d H else 0

def tagged (d : Domain A) (E S : A → Prop) (m a b : Nat) (H : A → Prop) :=
  classAt d E b (m+a) H ∧ ∀ x, soc H x → S x

def piece (d : Domain A) (E S : A → Prop) (m a b : Nat) :=
  (predicates d).sum (fun H => if tagged d E S m a b H then d.card / sz d H else 0)

theorem Ambient.mark (p : Ambient d E n m) (h : marks d E (m+n) t S) :
    t ≤ n ∧ sz d S = 2^(m+(n-t)) := by
  have hv := sz_mono (d:=d) h.2.2.1
  rw [p.dim,h.2.2.2.2] at hv
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv
  have := h.1
  exact ⟨by omega,by rw [h.2.2.2.2, show m+n-t=m+(n-t) by omega]⟩

theorem Ambient.tag_bounds (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (u : tagged d E S m a b H) : a ≤ n-t ∧ b ≤ m+a := by
  have hc := sz_mono (d:=d) u.2
  have hb := sz_mono (d:=d) (Flags.flag p.four u.1.1)
  rw [(p.mark h).2,u.1.2.2.2] at hc
  rw [u.1.2.2.1,u.1.2.2.2] at hb
  rw [Nat.pow_le_pow_iff_right (by decide : 1<2)] at hc hb
  omega

theorem Ambient.tag_iff (p : Ambient d E n m) (h : marks d E (m+n) t S) :
    soc H = V ∧ tagged d E S m a b H ↔
      subs d E S (2^(m+a)) V ∧ classAt d V b (m+a) H := by
  constructor
  · rintro ⟨rfl,⟨u,eh,hb,hc⟩,hs⟩
    exact ⟨⟨soc_base u,fun x hx => ⟨eh _ hx,p.incl _ hx⟩,hs,hc⟩,u,fun _ hx => hx.1,hb,hc⟩
  · rintro ⟨⟨_,ev,vs,hv⟩,u,vh,hb,hc⟩
    have he : V = soc H := eq_of_incl (fun x hx =>
      ⟨vh _ hx,h.2.2.2.1 x (vs _ hx)⟩) (hv.trans hc.symm)
    exact ⟨he.symm,⟨u,fun x hx => vh _ (ev x hx),hb,hc⟩,he ▸ vs⟩

theorem Ambient.piece_value (p : Ambient d E n m) (h : marks d E (m+n) t S) (a b : Nat) :
    piece d E S m a b = cellT n m t a b := by
  unfold piece cellT
  by_cases ha : a ≤ n-t ∧ b ≤ m+a
  · rw [ite_eq_left ha,← FlagMoments.choose d p.forced h.2.1 h.2.2.1 h.2.2.2.1
      p.dim (p.mark h).2 a,Nat.mul_assoc,sz,← Domain.mulRight,Domain.split _ (predicates d) soc]
    apply Domain.congr
    intro V
    by_cases hh : subs d E S (2^(m+a)) V
    · have hc := flag_weight d hh.1 (fun x hx => h.2.2.2.1 x (hh.2.2.1 x hx))
        p.four p.onto hh.2.2.2 p.rank ha.2 (Nat.le_refl _) (by omega)
      rw [Nat.sub_self,gauss,Nat.one_mul,show m+n-(m+a)=n-a by omega,
          show b*(n-a)+2*(m+n)-b-(m+a) = b*(n-a)+(n+m-b)+(n-a) by omega] at hc
      rw [ind,ite_eq_left hh,Nat.one_mul,← hc]
      apply Domain.congr
      intro H
      have := p.tag_iff (H:=H) (V:=V) (a:=a) (b:=b) h
      split <;> split <;> grind
    · rw [ind,ite_eq_right hh,Nat.zero_mul]
      apply zero_all
      intro H
      have := p.tag_iff (H:=H) (V:=V) (a:=a) (b:=b) h
      split <;> grind
  · rw [ite_eq_right ha]
    exact zero_all _ (fun _ => ite_eq_right (fun u => ha (p.tag_bounds h u)))


def restricted (d : Domain A) (E S H : A → Prop) : Nat :=
  if ∀ x, soc H x → S x then w d E H else 0

theorem Ambient.dimensions (p : Ambient d E n m) (e : eligible E H) :
    ∃ a b, a ≤ n ∧ b ≤ n+m ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^(m+a) := by
  obtain ⟨c,hc,sc⟩ := dim_exists d (soc_base e.1) wbase (fun _ h => h.2) p.rank
  obtain ⟨b,hb,sb⟩ := dim_exists d (dbl_base e.1) (soc_base e.1) (Flags.flag p.four e.1) sc
  have hm := sz_mono (d:=d) (p:=E) (q:=soc H) (fun x hx => ⟨e.2 x hx,p.incl x hx⟩)
  rw [p.dim,sc,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hm
  exact ⟨c-m,b,by omega,by omega,sb,by rw [Nat.add_sub_of_le hm,sc]⟩

theorem Ambient.partition (p : Ambient d E n m) (S : A → Prop) (f : (A → Prop) → Nat) :
    (predicates d).sum (fun H => restricted d E S H * f H) =
      totalTo (fun a => totalTo (fun b => (predicates d).sum (fun H =>
        if tagged d E S m a b H then d.card / sz d H * f H else 0)) (n+m)) n := by
  simp only [total_sum]
  apply Domain.congr
  intro H
  by_cases h : eligible E H ∧ (∀ x, soc H x → S x)
  · obtain ⟨a,b,ha,hb,db,sc⟩ := p.dimensions h.1
    have he (i j : Nat) : tagged d E S m i j H ↔ j=b ∧ i=a := by
      simp only [tagged,classAt,h.1.1,db,sc,pow_inj]
      have := h.1.2
      have := h.2
      grind
    have he' (i j : Nat) :
        (if tagged d E S m i j H then d.card / sz d H * f H else 0) =
        if j=b then (if i=a then d.card / sz d H * f H else 0) else 0 := by
      rw [he]
      split <;> grind
    have hs (i : Nat) :=
      total_single (fun _ => if i=a then d.card / sz d H * f H else 0) hb
    rw [restricted,ite_eq_left h.2,w,ite_eq_left h.1]
    simp only [he',hs]
    exact (total_single (fun _ => d.card / sz d H * f H) ha).symm
  · rw [show restricted d E S H=0 by unfold restricted w;split <;> grind,Nat.zero_mul]
    symm
    exact total_zero (fun _ _ => total_zero (fun _ _ => ite_eq_right fun u =>
      h ⟨⟨u.1.1,u.1.2.1⟩,u.2⟩))

theorem Ambient.count_fixed (p : Ambient d E n m) (h : marks d E (m+n) t S) :
    (predicates d).sum (restricted d E S) = count n m t := by
  have e := p.partition S (fun _ => 1)
  simp only [Nat.mul_one] at e
  rw [e,count,ite_eq_left (p.mark h).1]
  exact total_eq fun a _ => total_eq fun b _ => p.piece_value h a b

theorem Ambient.count_all (p : Ambient d E n m) :
    (predicates d).sum (w d E) = count n m 0 := by
  rw [← p.count_fixed (S:=W) ⟨Nat.zero_le _,wbase,p.incl,fun _ h => h,p.rank⟩]
  exact Domain.congr _ fun H => (ite_eq_left (show ∀ x, soc H x → W x from fun _ h => h.2)).symm

def X (d : Domain A) (r : Nat) (H K : A → Prop) :=
  r - Nat.log2 (sz d (soc (SumMem H K)))

theorem Ambient.through (p : Ambient d E n m) (u : eligible E H) (v : eligible E K) (t : Nat) :
    sz (predicates d) (fun S => marks d E (m+n) t S ∧ ∀ x, soc (SumMem H K) x → S x) =
      gauss (X d (m+n) H K) t := by
  have T := soc_base (u.1.join v.1)
  obtain ⟨k,hk,he⟩ := dim_exists d T wbase (fun _ h => h.2) p.rank
  have h := marks_through d T (fun _ h => h.2) (E:=E)
    (fun x hx => ⟨v.1.left_in x (u.2 x hx),p.incl x hx⟩) he
    (n:=m+n-k) (by rw [Nat.add_sub_of_le hk,p.rank]) t
  rw [Nat.add_sub_of_le hk] at h
  rw [h,X,he,Nat.log2_two_pow]


def weighted (d : Domain A) (E : A → Prop) (f : (A → Prop) → (A → Prop) → Nat) :=
  (predicates d).sum (fun H => (predicates d).sum (fun K => w d E H * w d E K * f H K))

def incidence (d : Domain A) (E S : A → Prop) :=
  weighted d E (fun H K => if ∀ x, soc (SumMem H K) x → S x then 1 else 0)

def moment (d : Domain A) (E : A → Prop) (r t : Nat) :=
  weighted d E (fun H K => gauss (X d r H K) t)

theorem Ambient.marked_formula (p : Ambient d E n m) (t : Nat) :
    moment d E (m+n) t =
      (predicates d).sum (fun S => if marks d E (m+n) t S then incidence d E S else 0) := by
  let D := predicates d
  let f (H K S : A → Prop) := if marks d E (m+n) t S ∧
      (∀ x, soc (SumMem H K) x → S x) then w d E H * w d E K else 0
  have first (H K : A → Prop) :
      w d E H * w d E K * gauss (X d (m+n) H K) t = D.sum (f H K) := by
    by_cases h : eligible E H ∧ eligible E K
    · rw [← p.through h.1 h.2,sz,← Domain.mulLeft]
      apply Domain.congr
      intro S
      unfold f
      rw [ind]
      split <;> simp
    · by_cases u : eligible E H
      · have v : ¬ eligible E K := fun e => h ⟨u,e⟩
        simp [w,f,v,Domain.const]
      · simp [w,f,u,Domain.const]
  have second (S : A → Prop) :
      D.sum (fun H => D.sum (fun K => f H K S)) =
      if marks d E (m+n) t S then incidence d E S else 0 := by
    by_cases hs : marks d E (m+n) t S
    · rw [ite_eq_left hs,incidence,weighted]
      apply Domain.congr
      intro H
      apply Domain.congr
      intro K
      unfold f
      split <;> split <;> grind
    · simp [f,hs,Domain.const]
  unfold moment weighted
  simp only [first]
  have hh (H : A → Prop) := D.swap D (f H)
  change D.sum (fun H => D.sum (fun K => D.sum (f H K))) = _
  simp only [hh]
  rw [D.swap]
  exact D.congr second

theorem monotone {Y : Type} (D : Domain Y) {f g : Y → Nat}
    (le : ∀ x, f x ≤ g x) : D.sum f ≤ D.sum g := by
  have h := D.add f (fun x => g x - f x)
  have he : (fun x => f x + (g x - f x)) = g :=
    funext fun x => Nat.add_sub_of_le (le x)
  rw [he] at h
  exact h ▸ Nat.le_add_right _ _

theorem pair_le (d : Domain A) (E S H K : A → Prop) :
    w d E H * w d E K * (if ∀ x, soc (SumMem H K) x → S x then 1 else 0) ≤
      restricted d E S H * restricted d E S K := by
  by_cases u : eligible E H
  · by_cases v : eligible E K
    · split
      · rename_i h
        have s : ∀ x, soc H x → S x := fun x hx => h x ⟨v.1.left_in x hx.1,hx.2⟩
        have t : ∀ x, soc K x → S x := fun x hx => h x ⟨u.1.right_in x hx.1,hx.2⟩
        rw [restricted,restricted,ite_eq_left s,ite_eq_left t,Nat.mul_one]
        exact Nat.le_refl _
      · simp
    · simp [w,v]
  · simp [w,u]

theorem Ambient.incidence_bound (p : Ambient d E n m) (h : marks d E (m+n) t S) :
    incidence d E S ≤ count n m t * count n m t := by
  rw [← p.count_fixed h,← Domain.mulRight]
  apply monotone
  intro H
  rw [← Domain.mulLeft]
  exact monotone _ (pair_le d E S H)

theorem Ambient.bound (p : Ambient d E n m) (t : Nat) :
    moment d E (m+n) t ≤ marked n m t := by
  rw [p.marked_formula,marked]
  split
  · rw [← marks_count d p.forced p.incl p.dim p.rank,Nat.mul_assoc,sz,← Domain.mulRight]
    apply monotone
    intro S
    by_cases h : marks d E (m+n) t S
    · rw [ind,ite_eq_left h,ite_eq_left h,Nat.one_mul]
      exact p.incidence_bound h
    · simp [ind,h]
  · rename_i h
    exact Nat.le_of_eq (zero_all _ fun _ => ite_eq_right (fun g => h (p.mark g).1))


def block (d : Domain A) (E : A → Prop) (r i : Nat) :=
  weighted d E (fun H K => if i=X d r H K then 1 else 0)

def normalizer (d : Domain A) (E : A → Prop) :=
  (predicates d).sum (w d E) * (predicates d).sum (w d E)

theorem weighted_by_rank (d : Domain A) (E : A → Prop) (r : Nat) (f : Nat → Nat) :
    totalTo (fun i => block d E r i * f i) r = weighted d E (fun H K => f (X d r H K)) := by
  unfold block weighted
  simp only [← Domain.mulRight,total_sum]
  apply Domain.congr
  intro H
  apply Domain.congr
  intro K
  have e (i : Nat) : w d E H * w d E K * (if i=X d r H K then 1 else 0) * f i =
      if i=X d r H K then w d E H * w d E K * f i else 0 := by split <;> simp
  simp only [e]
  exact total_single (fun i => w d E H * w d E K * f i) (Nat.sub_le ..)

theorem block_total (d : Domain A) (E : A → Prop) (r : Nat) :
    totalTo (block d E r) r = normalizer d E := by
  have h := weighted_by_rank d E r (fun _ => 1)
  simpa only [weighted,normalizer,Nat.mul_one,Domain.mulLeft,Domain.mulRight] using h

theorem Ambient.denominator (p : Ambient d E n m) :
    (normalizer d E:Rat) = denom n m := by
  rw [normalizer,p.count_all,denom]

def law (d : Domain A) (E : A → Prop) (r : Nat) : MomentLaw.Law where
  radius := r
  w i := (block d E r i : Rat) * ((normalizer d E:Rat))⁻¹
  positive := fun _ => Rat.mul_nonneg Rat.natCast_nonneg
    (by cases h : normalizer d E with
        | zero => rw [Rat.natCast_ofNat,Rat.inv_zero];exact Rat.le_refl
        | succ x => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))

theorem Ambient.normalized (p : Ambient d E n m) :
    Tails.sum (Tails.unsigned (m+n)) (law d E (m+n)).w = 1 := by
  have h := p.denominator
  rw [law,Tails.sum_right,NullLaw.total_cast,block_total,h,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (denom_pos _ _))]

theorem Ambient.moment_eq (p : Ambient d E n m) (t : Nat) :
    (law d E (m+n)).M t = (moment d E (m+n) t : Rat) / denom n m := by
  have he (i : Nat) : (law d E (m+n)).w i * (Newton.g i t : Rat) =
      ((block d E (m+n) i * gauss i t : Nat) : Rat) * (denom n m)⁻¹ := by
    rw [law,GaussianProducts.newton,Rat.natCast_mul]
    dsimp only
    rw [p.denominator]
    grind
  unfold MomentLaw.Law.M MomentLaw.Law.E
  simp only [he]
  rw [show (law d E (m+n)).radius = m+n from rfl,Tails.sum_right,NullLaw.total_cast,weighted_by_rank d E (m+n) (fun i => gauss i t)]
  rfl

theorem Ambient.counted (p : Ambient d E n m) : Counted (law d E (m+n)) n m := by
  intro t
  rw [p.moment_eq,Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact Rat.natCast_le_natCast.mpr (p.bound t)

theorem Ambient.uniform (p : Ambient d E n m) (t : Nat) :
    (law d E (m+n)).M t ≤ envelope n m t := upper p.counted t

end
end Dicyclic.MarkedWeights

end
section -- ActualLaw

/-!
Weighted laws on the free cover with their exact interpretation as
uniform pairs of exterior subgroups and as quotient defect statistics.
-/
namespace Dicyclic.ActualLaw

set_option maxHeartbeats 600000
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.OrderTypes Dicyclic.Cover Dicyclic.MarkedWeights Dicyclic.Tails

open scoped Classical
noncomputable section

theorem ambient (n m : Nat) : Ambient (freeDomain (n+m)) (E0 n m).val n m :=
  ⟨free_four,free_onto,by rw [free_W,Nat.add_comm],(E0 n m).property,kernel_in_W,kernel_dim _⟩

def law (n m : Nat) := MarkedWeights.law (freeDomain (n+m)) (E0 n m).val (m+n)

theorem normalized (n m : Nat) : sum (unsigned (m+n)) (law n m).w = 1 :=
  (ambient n m).normalized

theorem sample_eq (n m : Nat) (f : (Free (n+m) → Prop) → Nat) :
    sample (n:=n) (m:=m) (freeDomain (n+m)) f =
      (predicates (freeDomain (n+m))).sum (fun H => w (freeDomain (n+m)) (E0 n m).val H * f H) := by
  apply Domain.congr
  intro H
  by_cases h : allowed (E0 n m) H
  · rw [ite_eq_left h,w,ite_eq_left (show eligible (E0 n m).val H from h)]
  rw [ite_eq_right h,w,ite_eq_right (show ¬ eligible (E0 n m).val H from h),Nat.zero_mul]

theorem weighted_eq (n m : Nat) (f : Nat → Nat) :
    weighted (freeDomain (n+m)) (E0 n m).val
      (fun H K => f (X (freeDomain (n+m)) (m+n) H K)) =
      Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) f := by
  simp only [Cover.moment,sample_eq,weighted,← Domain.mulLeft,Nat.mul_assoc]
  apply Domain.congr
  intro H
  apply Domain.congr
  intro K
  rw [X,codim,Nat.add_comm m n]

theorem normalizer_eq (n m : Nat) :
    normalizer (freeDomain (n+m)) (E0 n m).val =
      Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) (fun _ => 1) := by
  rw [← weighted_eq]
  simp only [weighted,normalizer,Nat.mul_one,Domain.mulLeft,Domain.mulRight]



theorem expect (n m : Nat) (f : Nat → Nat) :
    (law n m).E (fun x => (f x:Rat)) =
    (Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) f:Rat) /
      (Cover.moment (n:=n) (m:=m) (freeDomain (n+m)) (fun _ => 1):Rat) := by
  have he (i : Nat) : (law n m).w i * (f i:Rat) =
      ((block (freeDomain (n+m)) (E0 n m).val (m+n) i * f i:Nat):Rat) *
        ((normalizer (freeDomain (n+m)) (E0 n m).val:Rat))⁻¹ := by
    rw [law,MarkedWeights.law,Rat.natCast_mul]
    dsimp only
    grind
  unfold MomentLaw.Law.E
  simp only [he]
  rw [show (law n m).radius = m+n from rfl,sum_right,NullLaw.total_cast,
    weighted_by_rank,weighted_eq,normalizer_eq,Rat.div_def]

variable {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat}

theorem external_test (p : Projection z B) (h : OfType B n m) (E : Domain B)
    (f : Nat → Nat) :
    (law n m).E (fun x => (f x:Rat)) =
    ((presentation E).outside p (fun H => (presentation E).outside p (fun K =>
      f (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)))):Rat) /
    (((Presentation.E (model E))^2 : Nat) : Rat) := by
  rw [expect,moment_const p h _ E,pair_law p h _ E]

theorem quotient_test (p : Projection z B) (h : OfType B n m) (E : Domain B)
    (f : Nat → Nat) :
    (law n m).E (fun x => (f x:Rat)) =
    ((points E).sum (fun s => (points E).sum (fun t =>
      (spaces E s).card * (spaces E t).card * f (defect E s t))) : Rat) /
      (((Presentation.E (model E))^2 : Nat) : Rat) := by
  rw [expect,moment_const p h _ E,moment_quotient p h _ E]

theorem external_q (p : Projection z B) (h : OfType B n m) (E : Domain B) :
    pairProbability z ((presentation E).outside p) = (law n m).E q := by
  rw [outside_mean p h (freeDomain (n+m)) E,Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev]
  have he : ∀ x, x ≤ m+n → q x = ((2^(n+m-x):Nat):Rat)*(((2^(n+m):Nat):Rat))⁻¹ := by
    intro x hx
    have hp : 0 < ((2^(n+m):Nat):Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
    have hh := Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)
    have ha : q x * ((2^(n+m):Nat):Rat) = ((2^(n+m-x):Nat):Rat) := by
      conv => lhs;arg 2;rw [show n+m=x+(n+m-x) by omega,Nat.pow_add,Rat.natCast_mul]
      have := q_clear x
      grind
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ hp <;> rw [ha,Rat.mul_assoc,hh,Rat.mul_one] <;> exact Rat.le_refl
  have aux (k : Nat) (hk : k ≤ m+n) :
      sum (unsigned k) (fun x => (law n m).w x * q x) =
      sum (unsigned k) (fun x => (law n m).w x *
        (((2^(n+m-x):Nat):Rat)*(((2^(n+m):Nat):Rat))⁻¹)) := by
    induction k with
    | zero => rw [unsigned,sum,sum,sum,sum,he 0 hk]
    | succ k ih => rw [unsigned,sum,sum,he (k+1) hk,ih (by omega)]
  have hx : (law n m).E q = (law n m).E (fun x =>
        ((2^(n+m-x):Nat):Rat)*(((2^(n+m):Nat):Rat))⁻¹) := aux _ (Nat.le_refl _)
  rw [hx,MomentLaw.Law.E_mul,expect,Rat.div_def]
  grind

end

end Dicyclic.ActualLaw

end
section -- MomentDom

/-!
A product of four geometric weights dominates the positive moment
series. The argument works for either parity and allows the finite
cutoffs to grow at different rates in the two sums being compared.
-/
namespace Dicyclic.MomentDom

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def allowance (m t : Nat) (s : Int) : Int :=
  let c := 2 - (m:Int) - t - s
  let d := (t:Int) - m + s - 2
  c*c + d*d

def loss (m t : Nat) := allowance m t 2 + allowance m t (-2) + 2*(t:Int)

theorem linear (m t : Nat) (x : Int) (a : Nat) (s : Int) :
    s*x + 2*(a:Int) ≤ MomentWeights.D m t x a + allowance m t s + 2*(t:Int) := by
  let c := 2 - (m:Int) - t - s
  let d := (t:Int) - m + s - 2
  have h := sq (2*(x+a)+c)
  have g := sq (2*(a:Int)+d)
  have := sq c
  have := sq d
  have hmt : 0 ≤ (m:Int)*t := Int.mul_nonneg (by omega) (by omega)
  unfold MomentWeights.D allowance
  unfold c d at *
  grind

theorem allowance_nn (m t : Nat) (s : Int) : 0 ≤ allowance m t s :=
  Int.add_nonneg (sq _) (sq _)

theorem envelope (m t : Nat) (x : Int) (a : Nat) :
    2*(x.natAbs:Int) + 2*(a:Int) ≤ MomentWeights.D m t x a + loss m t := by
  unfold loss
  have := allowance_nn m t 2
  have := allowance_nn m t (-2)
  have := linear m t x a 2
  have := linear m t x a (-2)
  omega

def constant (m t : Nat) : Rat := 16 * Q (-loss m t)
theorem constant_pos (m t : Nat) : 0 < constant m t :=
  Rat.mul_pos (by decide +kernel) (Q_pos _)

def geo (x : Int) (a : Nat) (y : Int) (b : Nat) := G x * (q a * (G y * q b))

theorem geo_nn (x : Int) (a : Nat) (y : Int) (b : Nat) : 0 ≤ geo x a y b :=
  Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (q_nn _) (q_nn _)))

theorem pair_le (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    pair m t x a y b ≤ constant m t * geo x a y b := by
  have he := envelope m t x a
  have he' := envelope m t y b
  have hx := Q_mono (show -loss m t + ((x.natAbs + (a+(y.natAbs+b)):Nat):Int) ≤
     (MomentWeights.D m t x a + MomentWeights.D m t y b)/2 by omega)
  rw [Q_add,Q_nat,q_add,q_add,q_add] at hx
  have hy := prod_le (recip_nn _) (recip_nn _) (recip_bound a) (recip_bound b)
  apply Rat.le_trans (prod_le (Q_nn _) (Rat.mul_nonneg (recip_nn _) (recip_nn _)) hx hy)
  unfold constant geo G
  grind


theorem cube_nn {f : Entry} (hf : ∀ x a y b, 0 ≤ f x a y b) (L : Nat) : 0 ≤ cube L f :=
  sum_nonneg _ fun x _ => sum_nonneg _ fun a _ =>
    sum_nonneg _ fun y _ => sum_nonneg _ fun b _ => hf x a y b

theorem cmp {f g : Entry} (L : Nat) (h : ∀ x a y b, f x a y b ≤ g x a y b) :
    cube L f ≤ cube L g :=
  sum_mono _ fun x _ => sum_mono _ fun a _ => sum_mono _ fun y _ =>
    sum_mono _ fun b _ => h x a y b

theorem mono {f : Entry} {L J : Nat} (h : L ≤ J) (hf : ∀ x a y b, 0 ≤ f x a y b) :
    cube L f ≤ cube J f := by
  unfold cube
  apply Rat.le_trans (signed_mono h fun x => sum_nonneg _ fun a _ =>
    sum_nonneg _ fun y _ => sum_nonneg _ fun b _ => hf x a y b)
  apply sum_mono; intro x _
  apply Rat.le_trans (unsigned_mono h fun a =>
    sum_nonneg _ fun y _ => sum_nonneg _ fun b _ => hf x a y b)
  apply sum_mono;intro a _
  apply Rat.le_trans (signed_mono h fun y => sum_nonneg _ fun b _ => hf x a y b)
  apply sum_mono;intro y _
  exact unsigned_mono h (hf x a y)

theorem cube_sub (L : Nat) (f g : Entry) :
    cube L (fun x a y b => f x a y b - g x a y b) = cube L f - cube L g := by
  simp only [cube,sum_sub]

theorem cube_mul (L : Nat) (c : Rat) (f : Entry) :
    cube L (fun x a y b => c * f x a y b) = c * cube L f := by
  simp only [cube,sum_left]

theorem geo_mass (L : Nat) : 36 - 84*q L ≤ cube L geo ∧ cube L geo ≤ 36 := by
  let u := sum (signed L) G
  let v := sum (unsigned L) q
  have he : cube L geo = (u*v)*(u*v) := by
    simp only [cube,geo,sum_left,sum_right,u,v];grind
  have h1 : u + 2*q L = 3 := Gs L
  have h2 : v + q L = 2 := Gu L
  have h3 : 0 ≤ u := sum_nonneg _ fun _ _ => q_nn _
  have h4 : 0 ≤ v := sum_nonneg _ fun _ _ => q_nn _
  have hn := q_nn L
  have h5 := prod_le h3 h4 (show u ≤ 3 by grind) (show v ≤ 2 by grind)
  have h6 := Rat.mul_nonneg hn hn
  have h7 : 6-7*q L ≤ u*v := by rw [show u = 3-2*q L by grind,show v=2-q L by grind];grind
  have hh : 0 ≤ (6-u*v)*(6-u*v) :=
    Rat.mul_nonneg (by grind) (by grind)
  rw [he]
  constructor
  · grind
  · have h := Rat.mul_nonneg h3 h4
    have hp := prod_le h h h5 h5
    grind


def Bound (C : Rat) (f : Entry) :=
  ∀ x a y b, 0 ≤ f x a y b ∧ f x a y b ≤ C * geo x a y b

variable {C : Rat} {f g : Entry} {L J : Nat}

theorem Bound.mass (h : Bound C f) (hC : 0 ≤ C) (L : Nat) :
    0 ≤ cube L f ∧ cube L f ≤ C*36 := by
  refine ⟨cube_nn (fun _ _ _ _ => (h _ _ _ _).1) _,?_⟩
  apply Rat.le_trans (cmp _ fun _ _ _ _ => (h _ _ _ _).2)
  rw [cube_mul]
  exact Rat.mul_le_mul_of_nonneg_left (geo_mass L).2 hC

theorem Bound.sub (h : Bound C f) (hC : 0 ≤ C) (hL : L ≤ J) :
    cube J f ≤ cube L f + C*84*q L := by
  have aux := mono (f := fun x a y b => C * geo x a y b - f x a y b) hL
    (fun _ _ _ _ => (Rat.le_iff_sub_nonneg _ _).mp (h _ _ _ _).2)
  rw [cube_sub,cube_sub,cube_mul,cube_mul] at aux
  have h1 := Rat.mul_le_mul_of_nonneg_left (geo_mass L).1 hC
  have h2 := Rat.mul_le_mul_of_nonneg_left (geo_mass J).2 hC
  grind

theorem Bound.close (h : Bound C f) (hC : 0 ≤ C) (hL : L ≤ J) :
    Close (cube J f) (cube L f) (C*84*q L) := by
  have he := mono hL (fun x a y b => (h x a y b).1)
  have hn := Rat.mul_nonneg hC (q_nn L)
  exact ⟨h.sub hC hL,by grind⟩

theorem small (C ε : Rat) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ L, C*84*q L ≤ ε := by
  have hp : 0 < C*84+1 := by grind
  obtain ⟨L,hL⟩ := q_small (ε/(C*84+1)) ((Rat.lt_div_iff hp).mpr (by grind))
  have h := (Rat.lt_div_iff hp).mp (hL L (Nat.le_refl _))
  have := q_nn L
  have := Rat.mul_nonneg hC (q_nn L)
  exact ⟨L,by grind⟩

theorem Bound.regular (h : Bound C f) (hC : 0 ≤ C) : Regular (fun L => cube L f) := by
  intro ε he
  obtain ⟨L,hL⟩ := small C (ε/2) hC (by grind)
  exact ⟨L,fun _ _ hi hj => ((h.close hC hi).trans (h.close hC hj).symm).enlarge (by grind)⟩

theorem Bound.restricted (h : Bound C f) (s t : Nat) :
    Bound C (MomentWeights.restricted s t f) := by
  intro x a y b
  unfold MomentWeights.restricted
  split
  · exact h _ _ _ _
  · have hh := h x a y b
    exact ⟨Rat.le_refl,Rat.le_trans hh.1 hh.2⟩

theorem pair_bound (m t : Nat) : Bound (constant m t) (pair m t) :=
  fun _ _ _ _ => ⟨pair_nn _ _ _ _ _ _,pair_le _ _ _ _ _ _⟩

theorem pair_regular (m t s : Nat) :
    Regular (fun L => cube L (restricted s t (pair m t))) :=
  ((pair_bound m t).restricted s t).regular (Rat.le_of_lt (constant_pos _ _))


theorem sum_regular {X : Type} (s : List X) {f : X → Nat → Rat}
    (h : ∀ x, Regular (f x)) : Regular (fun i => sum s (fun x => f x i)) := by
  induction s with
  | nil => exact fun ε he => ⟨0,fun _ _ _ _ => by simp [Close,sum,Rat.zero_add,Rat.le_of_lt he]⟩
  | cons x xs ih =>
    intro ε he
    obtain ⟨N,hN⟩ := h x (ε/2) (by grind)
    obtain ⟨M,hM⟩ := ih (ε/2) (by grind)
    refine ⟨N+M,fun i j hi hj => ?_⟩
    have h1 := hN i j (by omega) (by omega)
    have h2 := hM i j (by omega) (by omega)
    simp only [sum]
    unfold Close at *
    grind

theorem sum_match {X : Type} (s : List X) {f g : X → Nat → Rat}
    (h : ∀ x, Together (f x) (g x)) :
    Together (fun i => sum s (fun x => f x i)) (fun i => sum s (fun x => g x i)) := by
  induction s with
  | nil => exact fun ε he => ⟨0,fun _ _ => by simp [Close,sum,Rat.zero_add,Rat.le_of_lt he]⟩
  | cons x xs ih => exact (h x).add ih

variable {f g : Nat → Entry} {C D : Rat} {R : Nat → Nat}

def Diverges (R : Nat → Nat) := ∀ L, ∃ N, ∀ i, N ≤ i → L ≤ R i

theorem finite_regular (hf : ∀ x a y b, Regular (fun i => f i x a y b)) (L : Nat) :
    Regular (fun i => cube L (f i)) :=
  sum_regular (signed L) (fun x => sum_regular (unsigned L) (fun a =>
    sum_regular (signed L) (fun y => sum_regular (unsigned L) (fun b => hf x a y b))))

theorem finite_match
    (hf : ∀ x a y b, Together (fun i => f i x a y b) (fun i => g i x a y b)) (L : Nat) :
    Together (fun i => cube L (f i)) (fun i => cube L (g i)) :=
  sum_match (signed L) (fun x => sum_match (unsigned L) (fun a =>
    sum_match (signed L) (fun y => sum_match (unsigned L) (fun b => hf x a y b))))

theorem diagonal (hC : 0 ≤ C) (dom : ∀ i, Bound C (f i))
    (hf : ∀ x a y b, Regular (fun i => f i x a y b)) :
    Regular (fun i => cube i (f i)) := by
  intro ε he
  obtain ⟨L,hL⟩ := small C (ε/3) hC (by grind)
  obtain ⟨N,hN⟩ := finite_regular hf L (ε/3) (by grind)
  refine ⟨N+L,fun i j hi hj => ?_⟩
  have h1 := (dom i).close hC (by omega : L ≤ i)
  have h2 := (dom j).close hC (by omega : L ≤ j)
  exact ((h1.trans (hN i j (by omega) (by omega))).trans h2.symm).enlarge (by grind)

/-- Dominated passage to the limit. The finite rank and the truncation
index need not be equal. -/
theorem exchange (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : Diverges R)
    (dom : ∀ i, Bound C (f i)) (dom' : ∀ i, Bound D (g i))
    (hf : ∀ x a y b, Together (fun i => f i x a y b) (fun i => g i x a y b)) :
    Together (fun i => cube (R i) (f i)) (fun i => cube i (g i)) := by
  intro ε he
  obtain ⟨L,hL⟩ := small (C+D) (ε/2) (by grind) (by grind)
  obtain ⟨M,hM⟩ := hr L
  obtain ⟨N,hN⟩ := finite_match hf L (ε/2) (by grind)
  refine ⟨N+M+L,fun i hi => ?_⟩
  have h1 := (dom i).close hC (hM i (by omega))
  have h2 := (dom' i).close hD (by omega : L ≤ i)
  exact ((h1.trans (hN i (by omega))).trans h2.symm).enlarge (by grind)


end Dicyclic.MomentDom

end
section -- MomentFinite

/-!
The marked Gaussian counts in centered offset coordinates. Removing the
same positive unitScale from both counts leaves a factor independent of
the flags and three finite product corrections per flag.
-/
namespace Dicyclic.MomentFinite

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.GaussianProducts Dicyclic.MomentTail Dicyclic.MomentDom

def low (n m t : Nat) (x : Int) := ((x-(t:Int)+n+m)/2).toNat
def free (n m t : Nat) (x : Int) (a : Nat) := low n m t x+a-m

def Fits (n m t : Nat) (x : Int) (a : Nat) :=
  t ≤ n ∧ m ≤ low n m t x+a ∧ low n m t x+a+t ≤ n+m ∧
    x = 2*(low n m t x:Int) - n - m + t

instance (n m t : Nat) (x : Int) (a : Nat) : Decidable (Fits n m t x a) :=
  by unfold Fits;infer_instance

def cell (n m t : Nat) (x : Int) (a : Nat) :=
  if Fits n m t x a then
    cellT n m t (free n m t x a) (low n m t x)
  else 0

def expn (n m t : Nat) (x : Int) (a : Nat) :=
  weightPow n m t (free n m t x a) (low n m t x)

def correction (n m t : Nat) (x : Int) (a : Nat) :=
  if Fits n m t x a then
    P n * flagFactor (n-t) (low n m t x) (low n m t x+a) (free n m t x a)
  else 0

def centers (n m t : Nat) : Int := ((n:Int)+m)*(n+2-(t:Int)) + 2*(t:Int)*m

variable {n m t s a b : Nat} {x y : Int}

theorem Fits.parity (h : Fits n m t x a) : (x-(t:Int))%2 = (↑((n+m)%2):Int) := by
  unfold Fits at h;omega

theorem Fits.dim (h : Fits n m t x a) :
    free n m t x a ≤ n-t ∧ m+free n m t x a = low n m t x+a := by
  unfold Fits at h;unfold free;omega

theorem Fits.center (h : Fits n m t x a) :
    2*(expn n m t x a:Int) + MomentWeights.D m t x a = centers n m t := by
  obtain ⟨hg,hc⟩ := h.dim
  have ht := h.1
  have hb : low n m t x ≤ m + free n m t x a := by omega
  have hn : low n m t x ≤ n+m := by omega
  have he := congrArg (fun z : Nat => (z:Int)) (exact_weight ht hg hb)
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub (by omega : free n m t x a ≤ n),Int.natCast_sub hn,
    Int.natCast_add,Int.natCast_add,Int.natCast_add] at he
  have hu : (free n m t x a:Int) = (low n m t x:Int)+a-m := by omega
  have hx := h.2.2.2
  unfold expn MomentWeights.D centers
  generalize low n m t x = u at *
  generalize free n m t x a = v at *
  rw [hu] at he
  rw [hx]
  grind


variable {n m t s a b : Nat} {x y : Int}

theorem cell_formula (n m t : Nat) (x : Int) (a : Nat) :
    (cell n m t x a : Rat) * P n =
      Q (-(expn n m t x a:Int)) * (correction n m t x a * recip a) := by
  unfold cell correction
  split
  next h =>
    obtain ⟨hg,hc⟩ := h.dim
    have hb : low n m t x ≤ m+free n m t x a := by omega
    have e := flag hg hb (low n m t x * (n-free n m t x a) +
      (n+m-low n m t x) + (n-free n m t x a))
    rw [hc,show low n m t x+a-low n m t x = a by omega] at e
    rw [cellT,ite_eq_left ⟨hg,hb⟩,hc]
    rw [show P n * flagFactor (n-t) (low n m t x) (low n m t x+a) (free n m t x a) * recip a =
      P n * (flagFactor (n-t) (low n m t x) (low n m t x+a) (free n m t x a) * recip a)
        by rw [Rat.mul_assoc],← e]
    let f := (Flags.gauss (n-t) (free n m t x a) * Flags.gauss (low n m t x+a) (low n m t x) *
      2^(low n m t x * (n-free n m t x a) + (n+m-low n m t x) + (n-free n m t x a)) : Nat)
    let e' := expn n m t x a
    have hx : (f:Rat) * P n = Q (-(e':Int)) * (P n*((f:Rat)*q e')) := by
      rw [Q_neg,Q_nat]
      have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (q_pos e'))
      grind
    unfold e' expn weightPow at hx
    rw [hc] at hx
    unfold expn weightPow
    rw [hc]
    rw [show low n m t x+a-low n m t x = a by omega] at hx ⊢
    exact hx
  next => rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_mul,Rat.mul_zero]

def prefactor (m t : Nat) : Rat := Q ((t:Int)*(t-(m:Int))) * recip t

def unitScale (n m : Nat) : Rat := q ((n+m)*(n+2)) * (P n*P n)

theorem unitScale_pos (n m : Nat) : 0 < unitScale n m :=
  Rat.mul_pos (q_pos _) (Rat.mul_pos (P_pos _) (P_pos _))

theorem prefactor_pos (m t : Nat) : 0 < prefactor m t := Rat.mul_pos (Q_pos _) (recip_pos _)

theorem prefactor_zero (m : Nat) : prefactor m 0 = 1 := by
  simp only [prefactor,Int.natCast_zero,Int.zero_mul,Q_zero,Rat.one_mul]
  decide +kernel

theorem exponent_pair (h : Fits n m t x a) (k : Fits n m t y b) :
    (((n+m)*(n+2):Nat):Int) + -((t*(n-t):Nat):Int) +
      (-(expn n m t x a:Int)) + (-(expn n m t y b:Int)) =
    (t:Int)*(t-(m:Int)) + ((MomentWeights.D m t x a + MomentWeights.D m t y b)/2) := by
  have h1 := h.center
  have h2 := k.center
  have h3 : ((t*(n-t):Nat):Int) = (t:Int)*(n-(t:Int)) :=
    by rw [Int.natCast_mul,Int.natCast_sub h.1]
  have hc : (((n+m)*(n+2):Nat):Int) = centers n m t + (t:Int)*(n-(t:Int)) + (t:Int)*(t-(m:Int)) := by
    unfold centers
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_add]
    grind
  omega


def multiplicity (n m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) : Nat :=
  Flags.gauss n t * cell n m t x a * cell n m t y b

def adjust (n m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) : Rat :=
  ratio n (n-t) * (correction n m t x a * correction n m t y b)

/-- Exact positive rescaling, constant across all flags. The unmarked
denominator uses the same unitScale with t=0. -/
theorem marked_scale (n m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    unitScale n m * (multiplicity n m t x a y b : Rat) =
    prefactor m t * (pair m t x a y b * adjust n m t x a y b) := by
  rw [unitScale,multiplicity,Rat.natCast_mul,Rat.natCast_mul]
  by_cases h : Fits n m t x a
  · by_cases k : Fits n m t y b
    · have hq := congrArg Q (exponent_pair h k)
      rw [Q_add,Q_add,Q_add,Q_add,Q_nat] at hq
      rw [show q ((n+m)*(n+2)) * (P n * P n) *
          ((Flags.gauss n t : Rat) * cell n m t x a * cell n m t y b) =
          q ((n+m)*(n+2)) * (Flags.gauss n t:Rat) *
            ((cell n m t x a:Rat)*P n) * ((cell n m t y b:Rat)*P n) by grind,
          cell_formula,cell_formula,product h.1,← Q_pow]
      have he : q ((n+m)*(n+2)) *
          (Q (-((t*(n-t):Nat):Int)) * (P n*recip t*recip (n-t))) *
          (Q (-(expn n m t x a:Int)) * (correction n m t x a * recip a)) *
          (Q (-(expn n m t y b:Int)) * (correction n m t y b * recip b)) =
          (q ((n+m)*(n+2)) * Q (-((t*(n-t):Nat):Int)) * Q (-(expn n m t x a:Int)) *
            Q (-(expn n m t y b:Int))) *
          ((P n*recip t*recip (n-t)) * (correction n m t x a * recip a) *
            (correction n m t y b * recip b)) := by grind
      rw [he,hq]
      unfold prefactor MomentWeights.pair adjust ratio
      grind
    · unfold cell adjust correction
      rw [ite_eq_right k,ite_eq_right k,
        Rat.natCast_ofNat]
      grind
  · unfold cell adjust correction
    rw [ite_eq_right h,ite_eq_right h,
      Rat.natCast_ofNat]
    grind


abbrev Condition := Nat → Nat → Nat → Nat → Rat

def raw (n m t : Nat) (F : Condition) :=
  sum (unsigned n) fun g => sum (unsigned (n+m)) fun b =>
    sum (unsigned n) fun g' => sum (unsigned (n+m)) fun b' =>
      ((Flags.gauss n t * cellT n m t g b * cellT n m t g' b' : Nat) : Rat) * F g b g' b'

def atOffset (n m t : Nat) (F : Condition) : Entry :=
  fun x a y b => F (free n m t x a) (low n m t x) (free n m t y b) (low n m t y)

/-- Simultaneous validity and growth of the dimensions in a fixed cell. -/
theorem large {n m t s a N : Nat} {x : Int} (hs : (n+m)%2 = s)
    (hx : (x-(t:Int))%2 = s) (hn : 2*(N+m+t+a+x.natAbs) ≤ n) :
    Fits n m t x a ∧ N ≤ low n m t x ∧ N ≤ free n m t x a ∧
    N ≤ n-t-free n m t x a ∧ N+m+t+low n m t x ≤ n+m := by
  unfold Fits free low
  omega

def conditional (F : Condition) := ∀ g b g' b', 0 ≤ F g b g' b' ∧ F g b g' b' ≤ 1

def Converges (r : Nat → Nat) (m s t : Nat) (F : Nat → Condition) (target : Nat → Entry) :=
  ∀ x a y b, Parity s t x y →
    Together (fun i => atOffset (r i) m t (F i) x a y b) (fun i => target i x a y b)


theorem raw_zero {n m t : Nat} (h : n < t) (F : Condition) : raw n m t F = 0 := by
  have he : Flags.gauss n t = 0 := by
    have hz := Newton.above (R := Rat) n t h
    rw [newton] at hz
    exact Rat.natCast_inj.mp hz
  have zero (L : Nat) : sum (unsigned L) (fun _ => 0) = 0 := by
    induction L with
    | zero => simp [unsigned,sum,Rat.zero_add]
    | succ L ih => rw [unsigned,sum,ih,Rat.zero_add]
  simp only [raw,he,Nat.zero_mul,Rat.natCast_ofNat,Rat.zero_mul,zero]

end Dicyclic.MomentFinite

end
section -- MomentReindex

/-!
Change variables in the finite moment sum, including the full support
of the original dimensions and all impossible inclusions. The change
of variables applies to an arbitrary conditional test on the two flags.
-/
namespace Dicyclic.MomentReindex

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.MomentWeights Dicyclic.MomentFinite Dicyclic.MomentTail

theorem swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Rat) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sum]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sum,← ih,Rat.zero_add]
  | cons x xs ih =>
    simp only [sum,ih,Variation.sum_add]

theorem singleton_u (L j : Nat) (f : Nat → Rat) :
    sum (unsigned L) (fun i => if i=j then f i else 0) =
      if j ≤ L then f j else 0 := by
  induction L with
  | zero =>
    simp only [unsigned,sum,Rat.add_zero]
    split <;> split <;> first | rfl | congr 1 <;> omega | omega
  | succ L ih =>
    rw [unsigned,sum,ih]
    by_cases h : L+1 = j
    · subst j;rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left (by omega),Rat.add_zero]
    · rw [ite_eq_right h,Rat.zero_add]
      split <;> split <;> first | rfl | omega

theorem singleton_s (L : Nat) (y : Int) (f : Int → Rat) :
    sum (signed L) (fun x => if x=y then f x else 0) =
      if y.natAbs ≤ L then f y else 0 := by
  induction L with
  | zero =>
    simp only [signed,sum,Rat.add_zero]
    split <;> split <;> first | rfl | congr 1 <;> omega | omega
  | succ L ih =>
    rw [signed,sum,sum,ih]
    by_cases h : (L:Int)+1=y
    · subst y;rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left (by omega),Rat.zero_add,Rat.add_zero]
    by_cases k : -((L:Int)+1)=y
    · subst y;rw [ite_eq_right h,ite_eq_left rfl,ite_eq_right (by omega),
        ite_eq_left (by omega),Rat.zero_add,Rat.add_zero]
    rw [ite_eq_right h,ite_eq_right k,Rat.zero_add,Rat.zero_add]
    split <;> split <;> first | rfl | omega

def grid (n m : Nat) (f : Nat → Nat → Rat) :=
  sum (unsigned n) (fun g => sum (unsigned (n+m)) (f g))

def box2 (L : Nat) (f : Int → Nat → Rat) :=
  sum (signed L) (fun x => sum (unsigned L) (f x))

def inverse (n m t b : Nat) : Int := 2*(b:Int)-n-m+t

theorem dims {n m t b g : Nat} (ht : t ≤ n) (hg : g ≤ n-t) (hb : b ≤ m+g) :
    Fits n m t (inverse n m t b) (m+g-b) ∧
    low n m t (inverse n m t b) = b ∧ free n m t (inverse n m t b) (m+g-b) = g ∧
    (inverse n m t b).natAbs ≤ n+m+t ∧ m+g-b ≤ n+m+t := by
  unfold Fits free low inverse
  omega


variable {n m t g b a L : Nat} {x : Int}

def spread (n m t : Nat) (f : Nat → Nat → Rat) (g b : Nat) (x : Int) (a : Nat) :=
  if Fits n m t x a then
    if g = free n m t x a then
      if b = low n m t x then (cellT n m t g b:Rat) * f g b else 0
    else 0
  else 0

theorem spread_right (ht : t ≤ n) (f : Nat → Nat → Rat) (g b : Nat) :
    box2 (n+m+t) (spread n m t f g b) = (cellT n m t g b:Rat) * f g b := by
  have e (x : Int) (a : Nat) : spread n m t f g b x a =
      if x = inverse n m t b then
        if a = m+g-b then (cellT n m t g b:Rat) * f g b else 0
      else 0 := by
    by_cases h : g ≤ n-t ∧ b ≤ m+g
    · obtain ⟨hd,hl,hf,_,_⟩ := dims ht h.1 h.2
      unfold spread
      by_cases h1 : x = inverse n m t b ∧ a = m+g-b
      · rw [h1.1,h1.2,ite_eq_left hd,hf,hl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
      have h2 : Fits n m t x a → g = free n m t x a → b = low n m t x → False := by
        unfold Fits free inverse at *
        omega
      grind
    · simp [spread,cellT,h,Rat.zero_mul]
  by_cases h : g ≤ n-t ∧ b ≤ m+g
  · obtain ⟨_,_,_,hx,ha⟩ := dims ht h.1 h.2
    unfold box2
    have hm (x : Int) : sum (unsigned (n+m+t)) (spread n m t f g b x) =
      if x = inverse n m t b then (cellT n m t g b:Rat) * f g b else 0 := by
      rw [show spread n m t f g b x = fun a => _ from funext (e x)]
      by_cases h : x = inverse n m t b
      · simp only [ite_eq_left h]
        rw [singleton_u _ _ (fun _ => _),ite_eq_left ha]
      simp only [ite_eq_right h]
      have zs (L : Nat) : sum (unsigned L) (fun _ => 0) = 0 := by
        induction L with
        | zero => simp [unsigned,sum,Rat.zero_add]
        | succ L ih => rw [unsigned,sum,ih,Rat.zero_add]
      exact zs _
    simp only [hm]
    rw [singleton_s _ _ (fun _ => _),ite_eq_left hx]
  · have zs {X : Type} (l : List X) : sum l (fun _ => 0) = 0 := by
      induction l with
      | nil => rfl
      | cons x xs ih => rw [sum,ih,Rat.zero_add]
    unfold box2 spread
    simp [cellT,h,Rat.zero_mul,zs]


theorem spread_left (n m t : Nat) (f : Nat → Nat → Rat) (x : Int) (a : Nat) :
    grid n m (fun g b => spread n m t f g b x a) =
      (cell n m t x a : Rat) * f (free n m t x a) (low n m t x) := by
  have zs {X : Type} (l : List X) : sum l (fun _ => 0) = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [sum,ih,Rat.zero_add]
  by_cases h : Fits n m t x a
  · have hg : free n m t x a ≤ n := Nat.le_trans h.dim.1 (Nat.sub_le _ _)
    have hb : low n m t x ≤ n+m := by have := h.dim;omega
    have hm (g : Nat) :
        sum (unsigned (n+m)) (fun b => spread n m t f g b x a) =
          if g = free n m t x a then
            (cellT n m t g (low n m t x):Rat) * f g (low n m t x) else 0 := by
      unfold spread
      by_cases he : g = free n m t x a
      · simp only [ite_eq_left h,ite_eq_left he]
        rw [singleton_u _ _ (fun b => (cellT n m t g b:Rat) * f g b),ite_eq_left hb]
      simp only [ite_eq_left h,ite_eq_right he,zs]
    simp only [grid,hm,MomentFinite.cell,ite_eq_left h]
    rw [singleton_u _ _ (fun g => (cellT n m t g (low n m t x):Rat) * f g (low n m t x)),
      ite_eq_left hg]
  · simp [grid,spread,MomentFinite.cell,h,Rat.zero_mul,zs]

theorem swap_grid (n m L : Nat) (f : Nat → Nat → Int → Nat → Rat) :
    grid n m (fun g b => box2 L (f g b)) =
    box2 L (fun x a => grid n m (fun g b => f g b x a)) := by
  unfold grid box2
  have e (g : Nat) : sum (unsigned (n+m)) (fun b => sum (signed L) fun x => sum (unsigned L) (f g b x)) =
      sum (signed L) fun x => sum (unsigned L) fun a => sum (unsigned (n+m)) fun b => f g b x a := by
    rw [swap]
    simp only [swap (unsigned (n+m)) (unsigned L)]
  simp only [e]
  rw [swap]
  simp only [swap (unsigned n) (unsigned L)]

theorem one_flag {n m t : Nat} (ht : t ≤ n) (f : Nat → Nat → Rat) :
    grid n m (fun g b => (cellT n m t g b:Rat)*f g b) =
    box2 (n+m+t) (fun x a => (cell n m t x a:Rat)*f (free n m t x a) (low n m t x)) := by
  simp only [← spread_right ht f]
  rw [swap_grid]
  simp only [spread_left]


theorem raw_offset (n m t : Nat) (F : Condition) :
    raw n m t F = cube (n+m+t) (fun x a y b =>
      (multiplicity n m t x a y b:Rat) * atOffset n m t F x a y b) := by
  by_cases ht : t ≤ n
  · have raw_form : raw n m t F = (Flags.gauss n t:Rat) *
      grid n m (fun g b => (cellT n m t g b:Rat) *
        grid n m (fun g' b' => (cellT n m t g' b':Rat) * F g b g' b')) := by
      simp only [raw,grid,Rat.natCast_mul,Rat.mul_assoc,sum_left]
    rw [raw_form,one_flag ht]
    simp only [one_flag ht]
    simp only [cube,box2,multiplicity,atOffset,Rat.natCast_mul,Rat.mul_assoc,sum_left]
  rw [raw_zero (by omega)]
  have hz := Newton.above (R := Rat) n t (by omega)
  rw [GaussianProducts.newton] at hz
  have zs {X : Type} (l : List X) : sum l (fun _ => 0) = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [sum,ih,Rat.zero_add]
  simp only [cube,multiplicity,Rat.natCast_mul,hz,Rat.zero_mul,zs]

def term (n m t : Nat) (F : Condition) : Entry :=
  fun x a y b => pair m t x a y b * (adjust n m t x a y b * atOffset n m t F x a y b)

theorem raw_rescaled (n m t : Nat) (F : Condition) :
    unitScale n m * raw n m t F = prefactor m t * cube (n+m+t) (term n m t F) := by
  rw [raw_offset,← MomentDom.cube_mul,← MomentDom.cube_mul]
  apply congrArg (cube _)
  funext x a y b
  rw [← Rat.mul_assoc,marked_scale,term]
  grind

theorem nat_cast (f : Nat → Nat) (n : Nat) :
    sum (unsigned n) (fun i => (f i : Rat)) = (InternalBounds.totalTo f n : Rat) := by
  induction n with
  | zero => simp [unsigned,sum,InternalBounds.totalTo,Rat.add_zero]
  | succ n ih => rw [unsigned,sum,ih,InternalBounds.totalTo,Rat.natCast_add];grind

def unit : Condition := fun _ _ _ _ => 1

theorem raw_denom (n m : Nat) : raw n m 0 unit = denom n m := by
  let f (g b : Nat) := (cellT n m 0 g b:Rat)
  let h := grid n m f
  have he : h = (count n m 0:Rat) := by
    simp only [h,grid,f,nat_cast,count,ite_eq_left (Nat.zero_le _)]
  have hf : raw n m 0 unit = h*h := by
    simp only [h,grid,f,raw,unit,Rat.natCast_mul,Flags.gauss,Rat.natCast_ofNat,Rat.one_mul,
      Rat.mul_one,sum_left,sum_right]
  rw [hf,he,denom,Rat.natCast_mul]

theorem denom_rescaled (n m : Nat) :
    unitScale n m * denom n m = cube (n+m) (term n m 0 unit) := by
  rw [← raw_denom,raw_rescaled,prefactor_zero,Rat.one_mul,Nat.add_zero]


end Dicyclic.MomentReindex

end
section -- MomentTransfer

/-!
Domination of the finite marked weights and convergence of their
normalizing factors. The only input from the conditional geometry is
the bounded conditional expectation at each fixed pair of offsets.
-/
namespace Dicyclic.MomentTransfer

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentReindex

theorem split_factors (n m t : Nat) (x : Int) (a : Nat) (h : Fits n m t x a) :
    MomentFinite.correction n m t x a =
      ratio n (low n m t x) *
        (ratio (n-t) (free n m t x a) * ratio (low n m t x+a) (n-t-free n m t x a)) := by
  rw [MomentFinite.correction,ite_eq_left h,flagFactor]
  unfold ratio
  grind

theorem correction_bounds (n m t : Nat) (x : Int) (a : Nat) :
    0 ≤ MomentFinite.correction n m t x a ∧ MomentFinite.correction n m t x a ≤ 64 := by
  by_cases h : Fits n m t x a
  · rw [split_factors _ _ _ _ _ h]
    refine ⟨Rat.mul_nonneg (ratio_nn _ _) (Rat.mul_nonneg (ratio_nn _ _) (ratio_nn _ _)),?_⟩
    apply Rat.le_trans (prod_le (ratio_nn _ _) (Rat.mul_nonneg (ratio_nn _ _) (ratio_nn _ _))
      (ratio_le _ _) (prod_le (ratio_nn _ _) (ratio_nn _ _) (ratio_le _ _) (ratio_le _ _)))
    decide +kernel
  rw [MomentFinite.correction,ite_eq_right h];decide +kernel

theorem adjust_bounds (n m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    0 ≤ adjust n m t x a y b ∧ adjust n m t x a y b ≤ 16384 := by
  have hx := correction_bounds n m t x a
  have hy := correction_bounds n m t y b
  refine ⟨Rat.mul_nonneg (ratio_nn _ _) (Rat.mul_nonneg hx.1 hy.1),?_⟩
  apply Rat.le_trans (prod_le (ratio_nn _ _) (Rat.mul_nonneg hx.1 hy.1)
    (ratio_le _ _) (prod_le hx.1 hy.1 hx.2 hy.2))
  decide +kernel

theorem corr_error {n m t s a N : Nat} {x : Int} (hs : (n+m)%2 = s)
    (hx : (x-(t:Int))%2 = s) (hn : 2*(N+m+t+a+x.natAbs) ≤ n) :
    Close (MomentFinite.correction n m t x a) 1 (340*q N) := by
  obtain ⟨h,h1,h2,h3,_⟩ := large hs hx hn
  have e := joint_close (q_mono (by omega : N ≤ n)) (q_mono h1)
    (q_mono (by omega : N ≤ n-t)) (q_mono h2)
    (q_mono (by omega : N ≤ low n m t x+a)) (q_mono h3)
    (q_mono (by omega : N ≤ n)) (q_mono (by omega : N ≤ n))
  rw [show ratio n n = 1 from P_cancel _,Rat.mul_one] at e
  rw [split_factors n m t x a h];exact e

theorem adjust_error {n m t s a b N : Nat} {x y : Int} (hs : (n+m)%2=s)
    (hp : Parity s t x y)
    (hn : 2*(N+m+t+a+b+x.natAbs+y.natAbs) ≤ n) :
    Close (adjust n m t x a y b) 1 (262144*q N) := by
  have h := corr_error (N:=N) (a:=a) hs hp.1 (by omega)
  have k := corr_error (N:=N) (a:=b) hs hp.2 (by omega)
  have u := ratio_close (q_mono (by omega : N ≤ n)) (q_mono (by omega : N ≤ n-t))
  have hb := correction_bounds n m t y b
  have z := q_nn N
  have e := h.product k hb.1 (by decide +kernel) hb.2 (Rat.le_refl (a:=1)) (by grind) (by grind)
  have r := e.product u (ratio_nn _ _) (by decide +kernel) (ratio_le _ _)
    (by decide +kernel : (1:Rat)*1 ≤ 1) (by grind) (by grind)
  rw [Rat.mul_one,Rat.mul_one,Rat.mul_comm _ (ratio n (n-t))] at r
  exact r.enlarge (by grind)


def weighted (m s t : Nat) (g : Entry) :=
  restricted s t (fun x a y b => pair m t x a y b * g x a y b)

def Bounded (g : Entry) := ∀ x a y b, 0 ≤ g x a y b ∧ g x a y b ≤ 33

theorem weighted_bound {m s t : Nat} {g : Entry} (h : Bounded g) :
    Bound (33*constant m t) (weighted m s t g) := by
  apply Bound.restricted
  intro x a y b
  have hg := h x a y b
  refine ⟨Rat.mul_nonneg (pair_nn _ _ _ _ _ _) hg.1,?_⟩
  apply Rat.le_trans (prod_le (pair_nn _ _ _ _ _ _) hg.1 (pair_le _ _ _ _ _ _) hg.2)
  grind

theorem term_bound {n m t : Nat} {F : Condition} (h : conditional F) :
    Bound (16384*constant m t) (term n m t F) := by
  intro x a y b
  have hg : 0 ≤ atOffset n m t F x a y b ∧ atOffset n m t F x a y b ≤ 1 := h _ _ _ _
  have hu := adjust_bounds n m t x a y b
  refine ⟨Rat.mul_nonneg (pair_nn _ _ _ _ _ _) (Rat.mul_nonneg hu.1 hg.1),?_⟩
  apply Rat.le_trans (prod_le (pair_nn _ _ _ _ _ _) (Rat.mul_nonneg hu.1 hg.1)
    (pair_le _ _ _ _ _ _) (prod_le hu.1 hg.1 hu.2 hg.2))
  grind

variable {r : Nat → Nat} {m s t : Nat} {F : Nat → Condition} {G : Nat → Entry}

theorem point_together (hr : Diverges r) (hs : ∀ i, (r i+m)%2=s)
    (hf : ∀ i, conditional (F i)) (h : Converges r m s t F G)
    (x : Int) (a : Nat) (y : Int) (b : Nat) :
    Together (fun i => term (r i) m t (F i) x a y b)
      (fun i => weighted m s t (G i) x a y b) := by
  by_cases p : Parity s t x y
  · have hc : Together (fun i => adjust (r i) m t x a y b * atOffset (r i) m t (F i) x a y b)
        (fun i => G i x a y b) := by
      intro ε he
      obtain ⟨N,hN⟩ := q_small (ε/16384) (by grind)
      obtain ⟨I,hI⟩ := hr (2*(N+m+t+a+b+x.natAbs+y.natAbs))
      obtain ⟨J,hJ⟩ := h x a y b p (ε/2) (by grind)
      refine ⟨I+J,fun i hi => ?_⟩
      have hu : 0 ≤ atOffset (r i) m t (F i) x a y b ∧
          atOffset (r i) m t (F i) x a y b ≤ 1 := hf i _ _ _ _
      have hh := (adjust_error (hs i) p (hI i (by omega))).scale hu.1
      rw [Rat.mul_one,Rat.mul_comm _ (adjust _ _ _ _ _ _ _)] at hh
      apply (hh.trans (hJ i (by omega))).enlarge
      have := Rat.mul_le_mul_of_nonneg_right hu.2 (q_nn N)
      have := hN N (Nat.le_refl _)
      grind
    have hh := hc.mul (pair m t x a y b)
    simp only [weighted,restricted,ite_eq_left p,term,Rat.mul_comm (pair m t x a y b)]
    exact hh
  · have hz (i : Nat) : adjust (r i) m t x a y b = 0 := by
      by_cases h1 : Fits (r i) m t x a
      · have h2 : ¬Fits (r i) m t y b := fun h2 => p (by
          have hp := h1.parity; have hq := h2.parity
          rw [hs i] at hp hq
          exact ⟨hp,hq⟩)
        unfold adjust MomentFinite.correction
        rw [ite_eq_right h2,Rat.mul_zero,Rat.mul_zero]
      unfold adjust MomentFinite.correction
      rw [ite_eq_right h1,Rat.zero_mul,Rat.mul_zero]
    simp only [weighted,restricted,ite_eq_right p,term,hz,Rat.zero_mul,Rat.mul_zero]
    exact fun ε he => ⟨0,fun _ _ => by unfold Close;grind⟩


variable {r : Nat → Nat} {m s t : Nat} {F : Nat → Condition} {G : Nat → Entry}

theorem integral_together (hr : Diverges r) (hs : ∀ i, (r i+m)%2=s)
    (hf : ∀ i, conditional (F i)) (hg : ∀ i, Bounded (G i)) (h : Converges r m s t F G) :
    Together (fun i => cube (r i+m+t) (term (r i) m t (F i)))
      (fun i => cube i (weighted m s t (G i))) := by
  have hu : Diverges (fun i => r i+m+t) := by
    intro L
    obtain ⟨N,hN⟩ := hr L
    exact ⟨N,fun i hi => by have := hN i hi;dsimp;omega⟩
  have hn := constant_pos m t
  exact exchange (C:=16384*constant m t) (D:=33*constant m t)
    (by grind) (by grind) hu (fun i => term_bound (hf i)) (fun i => weighted_bound (hg i))
    (point_together hr hs hf h)

theorem transfer_numerator (hr : Diverges r) (hs : ∀ i, (r i+m)%2=s)
    (hf : ∀ i, conditional (F i)) (hg : ∀ i, Bounded (G i)) (h : Converges r m s t F G) :
    Together (fun i => unitScale (r i) m * raw (r i) m t (F i))
      (fun i => prefactor m t * cube i (weighted m s t (G i))) := by
  simp only [raw_rescaled,Rat.mul_comm (prefactor m t)]
  exact (integral_together hr hs hf hg h).mul _

theorem transfer_denominator (hr : Diverges r) (hs : ∀ i, (r i+m)%2=s) :
    Together (fun i => unitScale (r i) m * MomentTail.denom (r i) m)
      (fun i => cube i (restricted s 0 (pair m 0))) := by
  let one : Entry := fun _ _ _ _ => 1
  have h : Converges r m s 0 (fun _ => unit) (fun _ => one) := by
    intro x a y b _ ε he
    exact ⟨0, fun i hi => by unfold Close atOffset unit one;grind⟩
  have hh := transfer_numerator hr hs (fun _ _ _ _ _ => by unfold unit;decide +kernel)
    (fun _ _ _ _ _ => by unfold one;decide +kernel) h
  simp only [weighted,one,raw_denom,prefactor_zero,Rat.one_mul,Rat.mul_one] at hh
  exact hh


end Dicyclic.MomentTransfer

end
section -- MomentSeries

/-!
The positive double-flag series for a Gaussian moment. The expectation
uses the actual nullity probabilities of binary matrices. The bounds are
uniform in the truncation index, and the denominator is bounded away
from zero from the first nontrivial truncation on.
-/
namespace Dicyclic.MomentSeries

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentTransfer Dicyclic.NullLaw

noncomputable section

def target (m t L : Nat) : Entry :=
  fun x a y b => average (a+b) m t ((x+y)/2) L

def top (m s t L : Nat) := cube L (weighted m s t (target m t L))

def bottom (m s L : Nat) := cube L (restricted s 0 (pair m 0))

def quotient (m s t L : Nat) := prefactor m t * top m s t L / bottom m s L

theorem average_bounds (r m t : Nat) (x : Int) (L : Nat) :
    0 ≤ average r m t x L ∧ average r m t x L ≤ 33 := by
  have h (j : Nat) : 0 ≤ q (t*j)*IntersectionLimit.R (x-j) t L ∧
      q (t*j)*IntersectionLimit.R (x-j) t L ≤ 33 := by
    have hh := IntersectionLimit.bounds (x-j) (IntersectionLimit.power_test t) L
    refine ⟨Rat.mul_nonneg (q_nn _) hh.1,?_⟩
    apply Rat.le_trans (prod_le (q_nn _) hh.1 (q_one _) hh.2)
    have := q_one L
    grind
  refine ⟨sum_nonneg _ fun j _ => Rat.mul_nonneg (pmf_nn _ _ _) (h j).1,?_⟩
  apply Rat.le_trans (sum_mono _ (g := fun j => pmf r m j * 33)
    fun j _ => Rat.mul_le_mul_of_nonneg_left (h j).2 (pmf_nn _ _ _))
  rw [sum_right,pmf_total,Rat.one_mul]
  exact Rat.le_refl

theorem bounded (m t L : Nat) : Bounded (target m t L) :=
  fun _ _ _ _ => average_bounds _ _ _ _ _

theorem top_bound (m s t L : Nat) :
    0 ≤ top m s t L ∧ top m s t L ≤ 33*constant m t*36 := by
  exact (weighted_bound (s:=s) (m:=m) (t:=t) (bounded m t L)).mass
    (by have := constant_pos m t;grind) L

theorem top_regular (m s t : Nat) : Regular (top m s t) := by
  have h := constant_pos m t
  apply diagonal (f:=fun i => weighted m s t (target m t i))
    (C:=33*constant m t) (by grind) (fun i => weighted_bound (bounded m t i))
  intro x a y b
  by_cases hp : Parity s t x y
  · simp only [weighted,restricted,ite_eq_left hp,target]
    exact regular_scale (average_regular _ _ _ _) (pair_nn _ _ _ _ _ _)
  simp only [weighted,restricted,ite_eq_right hp]
  exact fun ε he => ⟨0,fun _ _ _ _ => by unfold Close;grind⟩

theorem bottom_regular (m s : Nat) : Regular (bottom m s) := pair_regular _ _ _


private theorem member {X : Type} {x : X} {xs : List X} (h : x ∈ xs) {f : X → Rat}
    (hf : ∀ y, 0 ≤ f y) : f x ≤ sum xs f := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [sum]
    rcases List.mem_cons.mp h with e|e
    · subst x
      have := sum_nonneg ys (f:=f) (fun z _ => hf z)
      grind
    have := ih e
    have := hf y
    grind

def floor (m s : Nat) := pair m 0 s 0 s 0

theorem floor_pos (m s : Nat) : 0 < floor m s := pair_pos _ _ _ _ _ _

theorem bottom_lower {s L : Nat} (hs : s ≤ 1) (hL : 1 ≤ L) (m : Nat) :
    floor m s ≤ bottom m s L := by
  have h : (s:Int) ∈ signed 1 := by
    have : s=0 ∨ s=1 := by omega
    rcases this with h|h <;> subst s <;> decide +kernel
  have h0 : 0 ∈ unsigned 1 := by decide +kernel
  let f := restricted s 0 (pair m 0)
  have hn (x : Int) (a : Nat) (y : Int) (b : Nat) : 0 ≤ f x a y b :=
    (((pair_bound m 0).restricted s 0) x a y b).1
  have he : floor m s = f s 0 s 0 := by
    unfold f restricted
    rw [ite_eq_left (by unfold Parity;omega)]
    rfl
  rw [he]
  apply Rat.le_trans _ (mono hL hn)
  unfold cube
  apply Rat.le_trans _ (member h fun x => sum_nonneg _ fun a _ =>
    sum_nonneg _ fun y _ => sum_nonneg _ fun b _ => hn x a y b)
  apply Rat.le_trans _ (member h0 fun a =>
    sum_nonneg _ fun y _ => sum_nonneg _ fun b _ => hn s a y b)
  apply Rat.le_trans _ (member h fun y => sum_nonneg _ fun b _ => hn s 0 y b)
  exact member h0 (hn s 0 s)

end

end Dicyclic.MomentSeries

end
section -- MomentLimit

/-!
Convergence to the normalized positive series of §5, including lower
bounds on its denominators and determinacy from its two parity sums.
The input consists of finite flag counts and the conditional law at
fixed offsets. The uniform moment bounds follow from these counts.
-/
namespace Dicyclic.MomentLimit

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentWeights Dicyclic.MomentDom Dicyclic.MomentFinite Dicyclic.MomentTransfer Dicyclic.MomentSeries

theorem quotient_error {u M ε : Rat} (hu : 0 < u) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ a b c d : Rat, 0 ≤ c → c ≤ M → u ≤ d →
      Close a c δ → Close b d δ → Close (a/b) (c/d) ε := by
  let K := M/u
  have hk : 0 ≤ K := by
    apply Rat.le_of_mul_le_mul_right _ hu
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hu)]
    exact hM
  have hkp : 0 < K+1 := by grind
  have h0 : 0 < ε*(u/2) := Rat.mul_pos he (by grind)
  have hd : 0 < ε*(u/2)/(K+1) := (Rat.lt_div_iff hkp).mpr (by grind)
  have small : ∃ δ : Rat, 0 < δ ∧ δ ≤ u/2 ∧ δ*(K+1) ≤ ε*(u/2) := by
    by_cases h : ε*(u/2)/(K+1) ≤ u/2
    · refine ⟨_,hd,h,?_⟩
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hkp)]
      exact Rat.le_refl
    have hl : u/2 ≤ ε*(u/2)/(K+1) := by grind
    have hh := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hkp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hkp)] at hh
    exact ⟨u/2,by grind,Rat.le_refl,hh⟩
  obtain ⟨δ,hδ,h1,h2⟩ := small
  refine ⟨δ,hδ,fun a b c d hc hm hdu hac hbd => ?_⟩
  have hp : 0 < d := by grind
  have hb : u/2 ≤ b := by unfold Close at hbd;grind
  have hb' : 0 < b := by grind
  have hy : 0 ≤ c/d := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.zero_mul]
    exact hc
  have hy' : c/d ≤ K := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    have h := Rat.mul_le_mul_of_nonneg_left hdu hk
    have hh : K * u = M := Rat.div_mul_cancel (Rat.ne_of_gt hu)
    grind
  have hh := hbd.scale hy
  have hh' := Rat.mul_le_mul_of_nonneg_right hy' (Rat.le_of_lt hδ)
  have h3 := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at hh
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hb' <;>
    simp only [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hb')] <;> grind


variable {a b c d : Nat → Rat}

theorem chain (h : Together a b) (k : Together b c) : Together a c := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (by grind)
  obtain ⟨M,hM⟩ := k (ε/2) (by grind)
  exact ⟨N+M,fun i hi => ((hN i (by omega)).trans (hM i (by omega))).enlarge (by grind)⟩

theorem reverse (h : Together a b) : Together b a := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun i hi => (hN i hi).symm⟩

theorem transport (h : Together a b) (k : Regular b) : Regular a := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/3) (by grind)
  obtain ⟨M,hM⟩ := k (ε/3) (by grind)
  refine ⟨N+M,fun i j hi hj => ?_⟩
  exact (((hN i (by omega)).trans (hM i j (by omega) (by omega))).trans
    (hN j (by omega)).symm).enlarge (by grind)

theorem quotient_match {u M : Rat} (hu : 0 < u) (hM : 0 ≤ M)
    (h : ∀ i, 1 ≤ i → 0 ≤ c i ∧ c i ≤ M ∧ u ≤ d i)
    (h1 : Together a c) (h2 : Together b d) :
    Together (fun i => a i / b i) (fun i => c i / d i) := by
  intro ε he
  obtain ⟨δ,hd,hh⟩ := quotient_error hu hM he
  obtain ⟨N,hN⟩ := h1 δ hd
  obtain ⟨L,hL⟩ := h2 δ hd
  refine ⟨N+L+1,fun i hi => ?_⟩
  obtain ⟨hc,hc',hd'⟩ := h i (by omega)
  exact hh _ _ _ _ hc hc' hd' (hN i (by omega)) (hL i (by omega))

theorem quotient_cauchy {u M : Rat} (hu : 0 < u) (hM : 0 ≤ M)
    (h : ∀ i, 1 ≤ i → 0 ≤ c i ∧ c i ≤ M ∧ u ≤ d i)
    (h1 : Regular c) (h2 : Regular d) :
    Regular (fun i => c i / d i) := by
  intro ε he
  obtain ⟨δ,hd,hh⟩ := quotient_error hu hM he
  obtain ⟨N,hN⟩ := h1 δ hd
  obtain ⟨L,hL⟩ := h2 δ hd
  refine ⟨N+L+1,fun i j hi hj => ?_⟩
  obtain ⟨hc,hc',hd'⟩ := h j (by omega)
  exact hh _ _ _ _ hc hc' hd' (hN i j (by omega) (by omega)) (hL i j (by omega) (by omega))


variable {m s t : Nat}

def ceiling (m t : Nat) := prefactor m t * (33*constant m t*36)

theorem ceiling_nn (m t : Nat) : 0 ≤ ceiling m t :=
  Rat.mul_nonneg (Rat.le_of_lt (prefactor_pos _ _)) (by have := constant_pos m t;grind)

theorem bounds (m t : Nat) (hs : s ≤ 1) (i : Nat) (hi : 1 ≤ i) :
    0 ≤ prefactor m t * top m s t i ∧
    prefactor m t * top m s t i ≤ ceiling m t ∧
    MomentSeries.floor m s ≤ bottom m s i := by
  have hh := Rat.le_of_lt (prefactor_pos m t)
  have h := top_bound m s t i
  exact ⟨Rat.mul_nonneg hh h.1,Rat.mul_le_mul_of_nonneg_left h.2 hh,bottom_lower hs hi m⟩

theorem quotient_regular (m t : Nat) (hs : s ≤ 1) : Regular (quotient m s t) := by
  exact quotient_cauchy (floor_pos m s) (ceiling_nn m t) (bounds m t hs)
    (NullLaw.regular_scale (top_regular m s t) (Rat.le_of_lt (prefactor_pos _ _)))
    (bottom_regular m s)

theorem quotient_eq {s' : Nat} (hs' : s' ≤ 1)
    (h : Together (top m s t) (top m s' t))
    (k : Together (bottom m s) (bottom m s')) :
    Together (quotient m s t) (quotient m s' t) := by
  unfold quotient
  apply quotient_match (floor_pos m s') (ceiling_nn m t) (bounds m t hs') _ k
  simp only [Rat.mul_comm (prefactor m t)]
  exact h.mul _

variable {r : Nat → Nat} {F : Nat → Condition}

theorem finite_limit (hs : s ≤ 1) (hr : Diverges r) (hp : ∀ i, (r i+m)%2=s)
    (hf : ∀ i, conditional (F i)) (h : Converges r m s t F (target m t)) :
    Together (fun i => raw (r i) m t (F i) / MomentTail.denom (r i) m) (quotient m s t) := by
  have hh := quotient_match (floor_pos m s) (ceiling_nn m t) (bounds m t hs)
    (transfer_numerator hr hp hf (bounded m t) h) (transfer_denominator hr hp)
  have he (i : Nat) :
      unitScale (r i) m * raw (r i) m t (F i) / (unitScale (r i) m * MomentTail.denom (r i) m) =
      raw (r i) m t (F i) / MomentTail.denom (r i) m := by
    rw [Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (unitScale_pos (r i) m))
    grind
  simp only [he] at hh
  exact hh


open MomentReindex MomentTail

theorem raw_max (n m t : Nat) : raw n m t unit = (marked n m t:Rat) := by
  by_cases h : t ≤ n
  · let f (g b : Nat) := (cellT n m t g b:Rat)
    let k := grid n m f
    have he : k = (count n m t:Rat) := by
      simp only [k,grid,f,nat_cast,count,ite_eq_left h]
    have hf : raw n m t unit = (Flags.gauss n t:Rat)*k*k := by
      simp only [k,grid,f,raw,unit,Rat.natCast_mul,Rat.mul_one,Rat.mul_assoc,sum_left,sum_right]
    rw [hf,he,marked,ite_eq_left h,Rat.natCast_mul,Rat.natCast_mul]
  rw [raw_zero (by omega),marked,ite_eq_right h,Rat.natCast_ofNat]

theorem raw_bound (n m t : Nat) {F : Condition} (h : conditional F) :
    raw n m t F ≤ (marked n m t:Rat) := by
  rw [← raw_max]
  exact sum_mono _ fun _ _ => sum_mono _ fun _ _ =>
    sum_mono _ fun _ _ => sum_mono _ fun _ _ =>
      Rat.mul_le_mul_of_nonneg_left (h _ _ _ _).2 Rat.natCast_nonneg

/-- A sequence of finite laws, with dimensions, the underlying finite
flag probabilities and their pointwise conditional limit at fixed offsets. -/
structure Samples (μ : Nat → Law) (r : Nat → Nat) (m s : Nat) : Prop where
  parity : ∀ i, (r i+m)%2=s
  growth : Diverges r
  decomposition : ∀ t, ∃ F : Nat → Condition,
      (∀ i, (μ i).M t = raw (r i) m t (F i) / denom (r i) m) ∧
      (∀ i, conditional (F i)) ∧ Converges r m s t F (target m t)

variable {μ ν : Nat → Law} {r r' : Nat → Nat} {m s s' : Nat}

theorem Samples.parity_le (p : Samples μ r m s) : s ≤ 1 := by have := p.parity 0;omega

theorem Samples.counted (p : Samples μ r m s) (i : Nat) : Counted (μ i) (r i) m := by
  intro t
  obtain ⟨F,h,hF,_⟩ := p.decomposition t
  rw [h,Rat.div_mul_cancel (Rat.ne_of_gt (denom_pos _ _))]
  exact raw_bound _ _ _ (hF i)

theorem Samples.moment (p : Samples μ r m s) (t : Nat) :
    Together (fun i => (μ i).M t) (quotient m s t) := by
  obtain ⟨F,h,hF,hc⟩ := p.decomposition t
  simp only [h]
  exact finite_limit p.parity_le p.growth p.parity hF hc

theorem Samples.formula (p : Samples μ r m s) (t : Nat) :
    Regular (fun i => (μ i).M t) ∧
      cut (fun i => (μ i).M t) = cut (quotient m s t) :=
  ⟨transport (p.moment t) (quotient_regular _ _ p.parity_le),(p.moment t).cut_eq⟩

theorem moment_equality (p : Samples μ r m s) (q : Samples ν r' m s')
    (h : ∀ t, Together (top m s t) (top m s' t)) (k : Together (bottom m s) (bottom m s')) :
    Matched μ ν :=
  fun t => chain (p.moment t) (chain (quotient_eq q.parity_le (h t) k) (reverse (q.moment t)))

theorem law_equality (p : Samples μ r m s) (q : Samples ν r' m s')
    (h : ∀ t, Together (top m s t) (top m s' t)) (k : Together (bottom m s) (bottom m s')) :
    ∀ j, Regular (fun i => (μ i).prob j) ∧ Regular (fun i => (ν i).prob j) ∧
      cut (fun i => (μ i).prob j) = cut (fun i => (ν i).prob j) :=
  determinacy p.counted q.counted (fun t => (p.formula t).1) (fun t => (q.formula t).1)
    (fun t => (moment_equality p q h k t).cut_eq)


end Dicyclic.MomentLimit

end
section -- NullMoments

/-! Newton moments of the nullity of a uniform binary matrix.
The incidence set consists of a matrix and a j-plane in its kernel. -/
namespace Dicyclic.NullMoments
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.KernelFlags
open Dicyclic.MatrixHit Dicyclic.NullLaw
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A] {U S : A → Prop} {r m j : Nat}

theorem model (m : Nat) : ∃ (A : Type) (_ : IntModule A) (d : Domain A),
    d.card = 2^m ∧ ∀ x : A, W x := by
  induction m with
  | zero =>
    exact ⟨Fin 1,inferInstance,cyclicDomain 1,cyclic_card 1,by unfold W; decide⟩
  | succ m ih =>
    obtain ⟨B,hB,d,h,hw⟩ := ih
    refine ⟨B × Fin 2,inferInstance,prodDomain d (cyclicDomain 2),?_,?_⟩
    · rw [product_card d (cyclicDomain 2),cyclic_card,h,Nat.pow_succ]
    · rintro ⟨x,y⟩
      exact Prod.ext (hw x) ((by decide : ∀ z : Fin 2, z+z=0) y)

theorem plane_count (d : Domain A) (u : Base U) (wu : ∀ x, U x → W x)
    (hu : sz d U = 2^m) (j : Nat) :
    sz (predicates d) (lower d U j) = gauss m j := by
  have f := FlagMoments.choose d (m:=0) (n:=m)
    (E:=fun x => x=0) ⟨rfl,by grind,by grind⟩ u (by rintro _ rfl;exact u.zero)
    wu (sz_one d 0) (by rw [Nat.zero_add];exact hu) j
  rwa [Nat.zero_add] at f

theorem factor_inclusion (e : Basis U m) {M : Mat j m} {N : Mat r m}
    (hm : full j m M) (he : ∀ a, ker e M a → ker e N a) :
    ∃ F : Mat r j, ∀ x, act r j F (act j m M x) = act r m N x := by
  let f (x : V j) := act r m N (Classical.choose (hm x))
  have hf (x : V m) : f (act j m M x) = act r m N x := by
    apply (act_eq ..).mp
    apply (ker_iff e N _).mp
    apply he
    rw [ker_iff,act_eq]
    exact Classical.choose_spec (hm _)
  have hf' (x y : V j) : f (add j x y) = add r (f x) (f y) := by
    obtain ⟨u,rfl⟩ := hm x
    obtain ⟨v,rfl⟩ := hm y
    rw [← act_add,hf,hf,hf,act_add]
  obtain ⟨F,hF⟩ := matrix_exists f hf'
  exact ⟨F,fun x => (hF _).trans (hf x)⟩

theorem annihilation (e : Basis U m) (d : Domain A) (hj : j ≤ m)
    (s : lower d U j S) (r : Nat) :
    sz (matDomain r m) (fun N => ∀ x, S x → ker e N x) = 2^(r*(m-j)) := by
  obtain ⟨M,hm,hs⟩ := prescribe (r:=m-j) e d (Nat.sub_le ..)
    (S:=S) (by rw [show m-(m-j)=j by omega];exact s)
  have hc (F : Mat r (m-j)) : ∃ N : Mat r m, ∀ x,
      act r m N x = act r (m-j) F (act (m-j) m M x) :=
    matrix_exists _ (by intro x y; rw [act_add,act_add])
  let C (F : Mat r (m-j)) := Classical.choose (hc F)
  have he (F : Mat r (m-j)) (x : V m) :
      act r m (C F) x = act r (m-j) F (act (m-j) m M x) := Classical.choose_spec (hc F) x
  rw [← mat_card,← sz_full,← hs]
  symm
  refine size_map _ _ C ?_ ?_ ?_
  · rintro F _ _ ⟨x,rfl,hx⟩
    rw [ker_iff,he,hx,act_zero]
  · intro F G _ _ H
    apply mat_ext
    intro y
    obtain ⟨x,rfl⟩ := hm y
    rw [← he,← he,H]
  · intro N h
    obtain ⟨F,hF⟩ := factor_inclusion e hm h
    exact ⟨F,trivial,mat_ext _ _ (fun x => (he _ x).trans (hF x))⟩


theorem incidences (e : Basis U m) (d : Domain A) (hj : j ≤ m) (r : Nat) :
    matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by
  let P (N : Mat r m) (S : A → Prop) := lower d (ker e N) j S
  have hp (N : Mat r m) : sz (predicates d) (P N) = gauss (nullity r m N) j :=
    plane_count d (ker_base e N) (fun x h => e.elementary x (ker_le e N x h))
      ((ker_count e d N).trans (nullity_spec _ _ N).2) j
  rw [← mat_sum,← (matDomain r m).congr hp,← plane_count d e.base e.elementary (e.size d)]
  unfold sz
  rw [(matDomain r m).swap,← Domain.mulRight]
  apply Domain.congr
  intro S
  by_cases h : lower d U j S
  · have eq : (fun N : Mat r m => P N S) = (fun N => ∀ x, S x → ker e N x) := by
      funext N
      exact propext ⟨fun h' => h'.2.2.1,fun g => ⟨h.1,h.2.1,g,h.2.2.2⟩⟩
    rw [show ind (lower d U j) S = 1 from ite_eq_left h,Nat.one_mul,← annihilation e d hj h r,← eq]
    rfl
  · rw [show ind (lower d U j) S = 0 from ite_eq_right h,Nat.zero_mul]
    apply zero_all
    intro N
    apply ite_eq_right
    intro f
    exact h ⟨f.1,f.2.1,fun x hx => ker_le e N _ (f.2.2.1 x hx),f.2.2.2⟩

theorem total (m j r : Nat) (hj : j ≤ m) :
    matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by
  obtain ⟨A,hA,d,h,hw⟩ := model m
  obtain ⟨e⟩ := basis_exists d (U:=fun _ => True) ⟨trivial,by simp,by simp⟩
    (fun x _ => hw x) ((sz_full d).trans h)
  exact incidences e d hj r

theorem expectation (m j r : Nat) (hj : j ≤ m) :
    Tails.sum (Tails.unsigned m) (fun i => pmf r m i * (Newton.g i j : Rat)) =
      (Newton.g m j : Rat) * Tails.q (j*r) := by
  simp only [GaussianProducts.newton]
  rw [pmf_weighted r m (fun i => gauss i j),total m j r hj]
  have he : 2^(r*m) = (2^(j*r) * 2^(r*(m-j)) : Nat) := by
    rw [← Nat.pow_add,Nat.mul_comm j r,← Nat.mul_add,Nat.add_sub_of_le hj]
  rw [he,ratio_cancel _ _ _ (Nat.two_pow_pos _)]
  have h := Rat.natCast_pos.mpr (Nat.two_pow_pos (j*r))
  have := Tails.q_clear (j*r)
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt h)
  rw [Rat.div_def]
  grind

theorem law_moment (m j r : Nat) (hj : j ≤ m) :
    (law r m).M j = (Newton.g m j : Rat) * Tails.q (j*r) := expectation m j r hj

end
end Dicyclic.NullMoments

end
section -- NullTransform

/-! Apply the finite interpolation argument to the actual nullity law. -/
namespace Dicyclic.NullTransform
open Dicyclic.Spectral Dicyclic.Newton Dicyclic.Tails Dicyclic.NullLaw
open Dicyclic.MomentWeights Dicyclic.OffsetShift Dicyclic.SignedTest
set_option maxHeartbeats 600000

theorem mem {i n : Nat} (h : i ∈ unsigned n) : i ≤ n := by
  induction n with
  | zero => simp only [unsigned,List.mem_singleton] at h;omega
  | succ n ih =>
    rw [unsigned,List.mem_cons] at h
    rcases h with e|e
    · omega
    · have := ih e;omega

theorem swap {X Y : Type} (s : List X) (r : List Y) (f : X → Y → Rat) :
    (sum s fun i => sum r (f i)) = sum r (fun j => sum s (fun i => f i j)) := by
  induction s with
  | nil =>
    simp only [sum]
    induction r with
    | nil => rfl
    | cons y r ih => rw [sum,← ih,Rat.add_zero]
  | cons x s ih =>
    simp only [sum,ih,Variation.sum_add]

theorem unsigned_total (f : Seq) (m : Nat) :
    sum (unsigned m) f = Cancellation.total f (m+1) := by
  induction m with
  | zero => rw [unsigned,sum,sum,Cancellation.total,Cancellation.total,Rat.add_comm]
  | succ m ih => rw [unsigned,sum,ih,Cancellation.total.eq_2 _ (m+1),Rat.add_comm]

theorem full (z : Rat) {i m : Nat} (hi : i ≤ m) :
    (sum (unsigned m) fun j => (g i j : Rat)*Newton.factor z j) = z^i := by
  induction hi with
  | refl =>
    rw [unsigned_total,← expansion z i]
    suffices ∀ k, Cancellation.total (fun j => g i j * Newton.factor z j) k = Newton.eval z i k from this _
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Cancellation.total,Newton.eval,ih]
  | @step m h ih =>
    rw [unsigned,sum,above i (m+1) (Nat.lt_succ_of_le h),Rat.zero_mul,Rat.zero_add,ih]

theorem gf (m r : Nat) (z : Rat) :
    (sum (unsigned m) fun i => pmf r m i * z^i) =
    sum (unsigned m) (fun j => g m j * q (j*r) * Newton.factor z j) := by
  let F := fun i j => pmf r m i * ((g i j : Rat) * Newton.factor z j)
  have left : (sum (unsigned m) fun i => pmf r m i * z^i) =
      sum (unsigned m) (fun i => sum (unsigned m) (F i)) := by
    apply sum_ext
    intro i hi
    unfold F
    rw [sum_left,full z (mem hi)]
  rw [left,swap _ _ F]
  apply sum_ext
  intro j hj
  unfold F
  simp only [← Rat.mul_assoc,sum_right,NullMoments.expectation m j r (mem hj)]

theorem functional (m r : Nat) (z : Rat) (f : Seq) :
    (sum (unsigned m) fun i => pmf r m i * (z^i * f i)) =
    sum (unsigned m) (fun j => g m j * q (j*r) * falling f z j 0) := by
  let A : Test := fun u => sum (unsigned m) fun i => pmf r m i * (z^i * u i)
  let B : Test := fun u => sum (unsigned m) fun j => g m j * q (j*r) * falling u z j 0
  have hA : Linear A :=
    linear_sum _ (fun i u => pmf r m i * (z^i * u i)) fun i =>
      ((eval_at i).times (z^i)).times _
  have hB : Linear B :=
    linear_sum _ (fun j u => g m j * q (j*r) * falling u z j 0) fun j =>
      (linear_falling z j 0).times _
  suffices A=B from congrFun this f
  apply Spectral.ext hA hB
  intro y
  unfold A B
  simp only [falling_geom,geom,Rat.pow_zero,Rat.mul_one,← Lean.Grind.CommSemiring.mul_pow]
  exact gf _ _ _

def seq (F : Int → Rat) (x : Int) : Seq := fun k => F (x-k)

def diff (F : Int → Rat) (t j : Nat) (x : Int) : Rat := falling (seq F x) (q t) j 0

theorem nullity (m r t : Nat) (F : Int → Rat) (x : Int) :
    (sum (unsigned m) fun i => pmf r m i * (q (t*i) * F (x-i))) =
    sum (unsigned m) (fun j => g m j * q (j*r) * diff F t j x) := by
  have eq (i : Nat) : q (t*i) = (q t)^i := by
    induction i with
    | zero => rw [Nat.mul_zero,q_zero,Rat.pow_zero]
    | succ i ih => rw [Nat.mul_succ,q_add,ih,Rat.pow_succ]
  simp only [eq]
  exact functional m r (q t) (seq F x)

theorem fall_at (F : Int → Rat) (t j k : Nat) (x : Int) :
    falling (seq F x) (q t) j k = diff F t j (x-k) := by
  suffices ∀ a, falling (seq F x) (q t) j (k+a) = falling (seq F (x-k)) (q t) j a from this 0
  intro a
  induction j generalizing a with
  | zero => simp only [falling,seq];rw [show x-((k+a:Nat):Int)=x-k-a by omega]
  | succ j ih =>
    simp only [falling,Spectral.step,Nat.add_assoc,ih]

theorem diff_step (F : Int → Rat) (t j : Nat) (x : Int) :
    diff F t (j+1) x = q t * diff F t j (x-1) - 2^j * diff F t j x := by
  change q t * falling (seq F x) (q t) j 1 - _ = _
  rw [fall_at]
  rfl

def adjust (F : Int → Rat) (m t N : Nat) : Seq :=
  fun k => Q (outside m t ((N:Int)-k)) * F ((N:Int)-k)

theorem adjust_step (m t : Nat) (x : Int) (hm : 1 ≤ m) :
    q (m-1) * Q (outside m t (x-1)) = Q (outside m t x) * q t := by
  rw [← Q_nat,← Q_nat,← Q_add,← Q_add]
  have : ((m-1:Nat):Int) = (m:Int)-1 := by omega
  unfold outside
  rw [this]
  congr 1
  grind

theorem adjusted (m t N : Nat) (hm : 1 ≤ m) (F : Int → Rat) (j k : Nat) :
    falling (adjust F m t N) (q (m-1)) j k =
      Q (outside m t ((N:Int)-k)) * diff F t j ((N:Int)-k) := by
  induction j generalizing k with
  | zero => simp only [falling,adjust,diff,seq,Int.natCast_zero,Int.sub_zero]
  | succ i ih =>
    rw [falling,Spectral.step,ih,ih,diff_step,show (N:Int)-((k+1:Nat):Int)=(N:Int)-k-1 by omega]
    have := adjust_step m t ((N:Int)-k) hm
    grind

def cell (m t L j : Nat) (F : Int → Rat) (x : Int) (a : Nat) (y : Int) (b : Nat) :=
  MomentWeights.pair m t x a y b *
    (q (j*(a+b)) * (mask L (m-j) x a * mask L (m-j) y b) * diff F t j ((x+y)/2))

def delta (t : Nat) (f : Entry) : Entry := fun x a y b =>
  restricted 0 t f x a y b - restricted 1 t f x a y b

theorem point (m L t j : Nat) (hm : 1 ≤ m) (F : Int → Rat)
    (x : Int) (a : Nat) (y : Int) (b : Nat) (h : x+y ≤ 2*((L+m:Nat):Int)) :
    tilt m L j x a * (tilt m L j y b * probe t (L+m)
      (falling (adjust F m t (L+m)) (q (m-1)) j) x a y b) =
      delta t (cell m t L j F) x a y b := by
  have hi : ((L+m:Nat):Int) - addr (L+m) x y = (x+y)/2 := by unfold addr;omega
  have e (s : Nat) (p : Parity s t x y) : tilt m L j x a *
      (tilt m L j y b * probe t (L+m)
        (falling (adjust F m t (L+m)) (q (m-1)) j) x a y b) =
      sgn t x * cell m t L j F x a y b := by
    unfold tilt probe cell
    rw [ite_eq_left (parity_even p),adjusted _ _ _ hm,hi,pair_eq p,
        Nat.mul_add,q_add (j*a) (j*b)]
    grind
  unfold delta restricted
  by_cases hp : Parity 0 t x y
  · rw [e _ hp,ite_eq_left hp,ite_eq_right (by unfold Parity at *;omega)]
    unfold sgn
    rw [ite_eq_left (by unfold Parity at hp;omega)];grind
  by_cases hq : Parity 1 t x y
  · rw [e _ hq,ite_eq_left hq,ite_eq_right hp]
    unfold sgn
    rw [ite_eq_right (by unfold Parity at hq;omega)];grind
  unfold probe
  rw [ite_eq_right hp,ite_eq_right hq,ite_eq_right (by unfold Parity at *;omega)]
  grind

theorem aggregate (m L t j : Nat) (hm : 1 ≤ m) (F : Int → Rat) :
    slice m L t j (falling (adjust F m t (L+m)) (q (m-1)) j) =
      cube (L+m) (delta t (cell m t L j F)) := by
  unfold slice OffsetShift.joint row cube
  apply sum_ext
  intro x hx
  apply sum_ext
  intro a _
  rw [← sum_left]
  apply sum_ext
  intro y hy
  rw [← sum_left]
  apply sum_ext
  intro b _
  exact point _ _ _ _ hm _ _ _ _ _ (by have := signed_le hx;have := signed_le hy;omega)

theorem finite_cancel (n L t : Nat) (F : Int → Rat) :
    (sum (unsigned (2*n+1)) fun j => (g (2*n+1) j : Rat) *
      cube (L+(2*n+1)) (delta t (cell (2*n+1) t L j F))) = 0 := by
  rw [unsigned_total]
  have h := cancel n L t (adjust F (2*n+1) t (L+(2*n+1)))
  unfold transform at h
  have e (j : Nat) := aggregate (2*n+1) L t j (by omega) F
  simp only [Nat.add_sub_cancel] at e
  simp only [e] at h
  exact h

end Dicyclic.NullTransform

end
section -- ParityMatch

/-! Absolute bounds, removal of the propagated cutoff, and equality of
the two parity sums in the limiting Gaussian moment formula. -/
namespace Dicyclic.ParityMatch
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentWeights Dicyclic.MomentDom
open Dicyclic.OffsetShift Dicyclic.SignedTest Dicyclic.NullTransform Dicyclic.MomentLaw
set_option maxHeartbeats 600000





theorem major_nn (j : Nat) : 0 ≤ major j := by
  induction j with
  | zero => decide +kernel
  | succ i ih => rw [major];exact Rat.add_nonneg ih (Rat.mul_nonneg (pow_nn _) ih)

def Bounded (F : Int → Rat) := ∀ x, Close (F x) 0 33

theorem diff_bound {F : Int → Rat} (h : Bounded F) (t j : Nat) (x : Int) :
    Close (diff F t j x) 0 (major j) := by
  induction j generalizing x with
  | zero => simpa only [major,diff,Spectral.falling,seq,Int.natCast_zero,Int.sub_zero] using h x
  | succ j ih =>
    have h1 := ((ih (x-1)).scale (q_nn t)).enlarge
      (Rat.mul_le_mul_of_nonneg_right (q_one t) (major_nn j))
    have h2 := (ih x).scale (pow_nn j)
    rw [major,diff_step]
    unfold Close at *
    grind

def term (m t j : Nat) (F : Int → Rat) : Entry :=
  fun x a y b => MomentWeights.pair m t x a y b * (q (j*(a+b))*diff F t j ((x+y)/2))

theorem masked (m t j L : Nat) (F : Int → Rat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    cell m t L j F x a y b =
    mask L (m-j) x a * mask L (m-j) y b * term m t j F x a y b := by
  unfold NullTransform.cell term
  grind

theorem bound {F : Int → Rat} (h : Bounded F) (m t j : Nat)
    (x : Int) (a : Nat) (y : Int) (b : Nat) :
    Close (term m t j F x a y b) 0 ((major j * constant m t)*geo x a y b) := by
  have aux := ((diff_bound h t j ((x+y)/2)).scale (q_nn (j*(a+b)))).enlarge
    (Rat.mul_le_mul_of_nonneg_right (q_one _) (major_nn _))
  have hh := (aux.scale (MomentWeights.pair_nn m t x a y b)).enlarge
    (Rat.mul_le_mul_of_nonneg_right (pair_le _ _ _ _ _ _) (Rat.mul_nonneg (by decide +kernel) (major_nn _)))
  unfold term Close at *
  grind

theorem cut_bound {F : Int → Rat} (h : Bounded F) (m t j L : Nat)
    (x : Int) (a : Nat) (y : Int) (b : Nat) :
    Close (delta t (cell m t L j F) x a y b) 0 ((major j * constant m t)*geo x a y b) := by
  obtain ⟨h1,h2⟩ := mask_unit L (m-j) x a
  obtain ⟨h3,h4⟩ := mask_unit L (m-j) y b
  have hv := prod_le h1 h3 h2 h4
  have hu := Rat.mul_nonneg h1 h3
  have ht := Rat.mul_nonneg
    (Rat.mul_nonneg (major_nn j) (Rat.le_of_lt (constant_pos m t))) (geo_nn x a y b)
  have ha := ((bound h m t j x a y b).scale hu).enlarge (Rat.mul_le_mul_of_nonneg_right hv ht)
  rw [← masked] at ha
  unfold delta restricted Close at *
  split <;> split <;> grind

theorem cube_add (L : Nat) (f g : Entry) :
    cube L (fun x a y b => f x a y b + g x a y b) = cube L f + cube L g := by
  simp only [cube,sum_add]

theorem signed_bound {C : Rat} (hC : 0 ≤ C) {f : Entry}
    (h : ∀ x a y b, Close (f x a y b) 0 (C*geo x a y b)) {i k : Nat} (hi : i ≤ k) :
    Close (cube k f) (cube i f) (C*84*q i) := by
  have plus := mono (f := fun x a y b => C * geo x a y b + f x a y b) hi
    (fun x a y b => by have := (h x a y b).2;grind)
  have minus := mono (f := fun x a y b => C * geo x a y b - f x a y b) hi
    (fun x a y b => by have := (h x a y b).1;grind)
  rw [cube_sub,cube_sub,cube_mul,cube_mul] at minus
  rw [cube_add,cube_add,cube_mul,cube_mul] at plus
  have h1 := Rat.mul_le_mul_of_nonneg_left (geo_mass i).1 hC
  have h2 := Rat.mul_le_mul_of_nonneg_left (geo_mass k).2 hC
  unfold Close;grind


theorem signed_inside {L : Nat} {x : Int} {a : Nat} (hx : x ∈ signed L) (ha : a ∈ unsigned L) :
    inside L x a := by
  refine ⟨?_,signed_le hx,mem ha⟩
  clear ha
  induction L with
  | zero => simp only [signed,List.mem_singleton] at hx;omega
  | succ i ih =>
    rw [signed,List.mem_cons,List.mem_cons] at hx
    rcases hx with e|e|e
    · omega
    · omega
    · have := ih e;omega

theorem unmask (m t j L : Nat) (F : Int → Rat) :
    cube L (delta t (NullTransform.cell m t (L+m) j F)) =
      cube L (delta t (term m t j F)) := by
  unfold cube
  apply sum_ext;intro x hx
  apply sum_ext;intro a ha
  apply sum_ext;intro y hy
  apply sum_ext;intro b hb
  have h : L+(m-j) ≤ L+m := by omega
  simp only [delta,restricted,masked,mask_one h (signed_inside hx ha),
    mask_one h (signed_inside hy hb),Rat.one_mul]

theorem tail_match (m t j : Nat) (F : Nat → Int → Rat) (h : ∀ L, Bounded (F L)) :
    Together (fun L => cube ((L+m)+m) (delta t (NullTransform.cell m t (L+m) j (F L))) * Newton.g m j)
      (fun L => cube L (delta t (term m t j (F L))) * Newton.g m j) := by
  apply Together.mul
  intro ε he
  have hc := Rat.mul_nonneg (major_nn j) (Rat.le_of_lt (constant_pos m t))
  obtain ⟨N,hN⟩ := MomentDom.small _ _ hc he
  refine ⟨N, fun L hL => ?_⟩
  dsimp only
  rw [← unmask]
  apply (signed_bound hc (cut_bound (h L) m t j (L+m)) (by omega : L ≤ L+m+m)).enlarge
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (q_mono hL)
    (Rat.mul_nonneg hc (by decide +kernel))) hN

noncomputable def whole (m t : Nat) (F : Int → Rat) : Entry := fun x a y b =>
  MomentWeights.pair m t x a y b *
    sum (unsigned m) (fun i => NullLaw.pmf (a+b) m i * (q (t*i)*F ((x+y)/2-i)))

theorem reassemble (m t : Nat) (F : Int → Rat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    whole m t F x a y b =
      sum (unsigned m) (fun j => term m t j F x a y b * Newton.g m j) := by
  unfold whole term
  rw [nullity,← sum_left]
  apply sum_ext
  intro j _
  grind

theorem parity_sum (m t : Nat) (F : Int → Rat) (x : Int) (a : Nat) (y : Int) (b : Nat) :
    delta t (whole m t F) x a y b =
    sum (unsigned m) (fun j => delta t (term m t j F) x a y b * Newton.g m j) := by
  unfold delta restricted
  rw [reassemble]
  generalize unsigned m = xs
  induction xs with
  | nil => simp only [sum];grind
  | cons j xs ih => simp only [sum];grind

theorem combine (m t L : Nat) (F : Int → Rat) :
    cube L (restricted 0 t (whole m t F)) - cube L (restricted 1 t (whole m t F)) =
    sum (unsigned m) (fun j => cube L (delta t (term m t j F)) * Newton.g m j) := by
  rw [← cube_sub]
  change cube L (delta t (whole m t F)) = _
  unfold cube
  simp only [parity_sum]
  have aux {X : Type} (xs : List X) (f : X → Nat → Rat) :
      (sum xs fun x => sum (unsigned m) (f x)) = sum (unsigned m) fun j => sum xs (fun x => f x j) :=
    swap _ _ _
  simp only [aux,sum_right]

theorem together (n t : Nat) (F : Nat → Int → Rat) (h : ∀ L, Bounded (F L)) :
    Together (fun L => cube L (restricted 0 t (whole (2*n+1) t (F L))))
      (fun L => cube L (restricted 1 t (whole (2*n+1) t (F L)))) := by
  intro ε he
  obtain ⟨N,hN⟩ := sum_match (unsigned (2*n+1)) (fun j => tail_match (2*n+1) t j F h) ε he
  refine ⟨N, fun L hL => ?_⟩
  specialize hN L hL
  have e := finite_cancel n (L+(2*n+1)) t (F L)
  have g := combine (2*n+1) t L (F L)
  simp only [Rat.mul_comm (Newton.g (2*n+1) _ : Rat)] at e
  dsimp only at hN
  rw [e,← g] at hN
  unfold Close at *
  grind

open Dicyclic.MomentSeries

theorem top_match (n t : Nat) : Together (top (2*n+1) 0 t) (top (2*n+1) 1 t) := by
  apply together n t (fun L x => IntersectionLimit.R x t L)
  intro L x
  have ⟨h1,h2⟩ := IntersectionLimit.bounds x (IntersectionLimit.power_test t) L
  have := q_one L
  unfold Close IntersectionLimit.R
  grind

theorem unit (m : Nat) : whole m 0 (fun _ => 1) = MomentWeights.pair m 0 := by
  funext x a y b
  unfold whole
  simp only [Nat.zero_mul,q_zero,Rat.mul_one,NullLaw.pmf_total]

theorem bottom_match (n : Nat) : Together (bottom (2*n+1) 0) (bottom (2*n+1) 1) := by
  have h := together n 0 (fun _ _ => 1) (by intro L x;unfold Close;grind)
  simp only [unit] at h
  exact h

end Dicyclic.ParityMatch

end
section -- LiftMaps

/-! The difference of two sections, in coordinates on its domain
and on W/(V+V'). Uniformity is proved for every matrix, followed by
the equality of the induced distributions of the codimension. -/

namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}

def coord (e : Basis S c) (a : A) :=
  if h : S a then Classical.choose ((e.range _).mp h) else zero c

theorem coord_map (e : Basis S c) (x : V c) : coord e (e.map x) = x := by
  rw [coord,dite_eq_left (e.mem _)]
  exact e.inj (Classical.choose_spec ((e.range _).mp (e.mem x)))

theorem map_coord (e : Basis S c) (a : A) (ha : S a) : e.map (coord e a) = a := by
  obtain ⟨x,rfl⟩ := (e.range _).mp ha
  rw [coord_map]

theorem coord_add (e : Basis S c) {a b : A} (ha : S a) (hb : S b) :
    coord e (a+b) = add c (coord e a) (coord e b) := by
  apply e.inj
  rw [map_coord _ _ (e.base.plus ha hb),e.add,map_coord _ _ ha,map_coord _ _ hb]

structure Target (T : A → Prop) (k : Nat) where
  map : A → V k
  plus : ∀ a b, W a → W b → map (a+b) = add k (map a) (map b)
  onto : ∀ y, ∃ a, W a ∧ map a = y
  kernel : ∀ x, W x → (map x = zero k ↔ T x)

namespace Target
variable (q : Target T k)

theorem eq_iff {a b : A} (ha : W a) (hb : W b) :
    q.map a = q.map b ↔ T (a-b) := by
  unfold W at hb
  rw [show a-b=a+b by grind,← q.kernel _ (wbase.plus ha hb),
    q.plus _ _ ha hb,MatrixHit.eq_iff]

def rep (y : V k) := Classical.choose (q.onto y)

theorem mem (y : V k) : W (q.rep y) := (Classical.choose_spec (q.onto y)).1
theorem image (y : V k) : q.map (q.rep y) = y := (Classical.choose_spec (q.onto y)).2

end Target

theorem target_exists (d : Domain A) (t : Base T) (wt : ∀ a, T a → W a)
    (hw : sz d W = 2^r) (ht : sz d T = 2^(r-k)) (kr : k ≤ r) :
    Nonempty (Target T k) := by
  obtain ⟨e⟩ := basis_exists d wbase (fun _ h => h) hw
  obtain ⟨M,hM,he⟩ := prescribe e d kr (S := T)
    ⟨t,by rintro _ rfl;exact t.zero,wt,ht⟩
  refine ⟨⟨fun a => act k r M (coord e a),?_,?_,?_⟩⟩
  · intro a b ha hb
    rw [coord_add e ha hb,act_add]
  · intro y
    obtain ⟨x,rfl⟩ := hM y
    exact ⟨_,e.mem x,by rw [coord_map]⟩
  · intro a ha
    rw [← he, ← ker_iff e M,map_coord e _ ha]

def reprMap (e : Basis S j) (q : Target T k) (N : Mat k j) (a : A) :=
  q.rep (act k j N (coord e a))

theorem repr_mod (e : Basis S j) (q : Target T k) (N : Mat k j) :
    ModMap S T (reprMap e q N) where
  mem := fun _ => q.mem _
  add := by
    intro a b ha hb
    unfold reprMap
    rw [← q.eq_iff (wbase.plus (q.mem _) (q.mem _)) (q.mem _),q.plus _ _ (q.mem _) (q.mem _)]
    rw [q.image,q.image,q.image,coord_add e ha hb,act_add]

theorem mod_linear (e : Basis S j) (q : Target T k) {f : A → A} (hf : ModMap S T f) :
    ∃ N : Mat k j, ∀ x, act k j N x = q.map (f (e.map x)) := by
  apply matrix_exists
  intro x y
  rw [e.add,← q.plus _ _ (hf.mem (e.mem x)) (hf.mem (e.mem y))]
  symm
  exact (q.eq_iff (wbase.plus (hf.mem (e.mem _)) (hf.mem (e.mem _)))
    (hf.mem (e.base.plus (e.mem _) (e.mem _)))).mpr (hf.add (e.mem x) (e.mem y))

theorem linear_diff (H : Fiber U P) (K : Fiber U' P') :
    ModMap (Flags.meet U U') (SumMem P P') (diff H.val K.val) := by
  have h := diff_linear H.property.1 K.property.1
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  exact h

variable (e : Basis (Flags.meet U U') j) (q : Target (SumMem P P') k)
variable (H : Fiber U P) (K : Fiber U' P')

def matrix := Classical.choose (mod_linear e q (linear_diff H K))

theorem matrix_act (x : V j) :
    act k j (matrix e q H K) x = q.map (diff H.val K.val (e.map x)) :=
  Classical.choose_spec (mod_linear e q (linear_diff H K)) x

theorem matrix_iff (N : Mat k j) :
    matrix e q H K = N ↔ realizes K (reprMap e q N) H := by
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := (e.range _).mp ha
    unfold reprMap
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,
      coord_map,← matrix_act e q H K,h]
  · intro h
    apply mat_ext
    intro x
    have hh := h _ (e.mem x)
    unfold reprMap at hh
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,coord_map] at hh
    exact (matrix_act e q H K x).trans hh

theorem matrix_uniform (d : Domain A) (four : ∀ x : A, W (x+x)) (hs : Domain (Fiber U P))
    (H₀ : Fiber U P) (M N : Mat k j) :
    sz hs (fun H => matrix e q H K = M) = sz hs (fun H => matrix e q H K = N) := by
  have h := uniform_difference four d hs H₀ K (repr_mod e q M) (repr_mod e q N)
  simp only [sz,show (fun H => matrix e q H K = M) = realizes K (reprMap e q M) from
    funext fun _ => propext (matrix_iff ..),
    show (fun H => matrix e q H K = N) = realizes K (reprMap e q N) from
    funext fun _ => propext (matrix_iff ..)]
  exact h


theorem uniform_sum {X Y : Type} (d : Domain X) (e : Domain Y)
    (f : X → Y) (g : Y → Nat)
    (h : ∀ _x : X, ∀ i j, sz d (fun y => f y=i) = sz d (fun y => f y=j)) :
    d.sum (fun x => g (f x))*e.card = d.card*e.sum g := by
  by_cases hx : ∃ x : X, True
  · obtain ⟨x,_⟩ := hx
    let a := sz d (fun y => f y = f x)
    have hc : d.card = a*e.card := by
      rw [← sz_full d,← sz_full e]
      apply uniform_fibers d e f _ _ _ (fun _ _ => trivial)
      intro y _
      simp only [true_and]
      exact h x y _
    have he : d.sum (fun x => g (f x)) = a * e.sum g := by
      rw [d.split e f,← e.mulLeft]
      apply e.congr
      intro y
      rw [show a = sz d (fun z => f z=y) from h x _ _,sz,← d.mulRight]
      apply d.congr
      intro z
      by_cases hz : f z=y <;> simp [ind,hz]
    rw [hc,he,Nat.mul_right_comm]
  · have hz (f : X → Nat) : d.sum f = 0 :=
      zero_all d (fun x => (hx ⟨x,trivial⟩).elim)
    simp only [Domain.card,hz,Nat.zero_mul]

theorem matrix_sum (d : Domain A) (four : ∀ x : A, W (x+x))
    (hs : Domain (Fiber U P)) (f : Mat k j → Nat) :
    hs.sum (fun H => f (matrix e q H K))*2^(k*j) = hs.card*matrices k j f := by
  rw [← mat_card,← mat_sum]
  exact uniform_sum _ _ (fun H => matrix e q H K) f (fun H => matrix_uniform e q K d four hs H)

theorem image_iff (a : A) :
    soc (SumMem H.val K.val) a ↔ W a ∧ spans k j (matrix e q H K) (q.map a) := by
  have h := sum_image H.property.1 K.property.1 a
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  constructor
  · intro ha
    obtain ⟨x,hx,he⟩ := h.mp ha
    obtain ⟨v,rfl⟩ := (e.range _).mp hx
    refine ⟨ha.2,v,?_⟩
    rw [matrix_act]
    exact ((q.eq_iff ha.2 ((linear_diff H K).mem hx)).mpr he).symm
  · rintro ⟨ha,v,hv⟩
    rw [matrix_act] at hv
    exact h.mpr ⟨_,e.mem v,(q.eq_iff ha ((linear_diff H K).mem (e.mem v))).mp hv.symm⟩

theorem fiber_size (d : Domain A) (q : Target T k) (wt : ∀ a, T a → W a)
    (y : V k) : sz d (fun a => W a ∧ q.map a = y) = sz d T := by
  obtain ⟨b,hb,rfl⟩ := q.onto y
  refine Eq.trans ?_ (translate_sz d T b)
  congr 1
  funext a
  exact propext ⟨fun h => (q.eq_iff h.1 hb).mp h.2,fun h => by
    have ha := wbase.plus (wt _ h) hb
    rw [AddCommGroup.sub_add_cancel] at ha
    exact ⟨ha,(q.eq_iff ha hb).mpr h⟩⟩

include H K in
theorem soc_le (a : A) (ha : SumMem P P' a) : W a := by
  obtain ⟨b,c,hb,hc,rfl⟩ := ha
  rw [← H.property.2.2] at hb
  rw [← K.property.2.2] at hc
  exact wbase.plus hb.2 hc.2

def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)

theorem image_size (d : Domain A) :
    sz d (soc (SumMem H.val K.val)) = sz d (SumMem P P') * imageSize (matrix e q H K) := by
  apply uniform_fibers d (vecDomain k) q.map _ _ _ (fun a ha => ((image_iff e q H K a).mp ha).2)
  intro y hy
  refine Eq.trans ?_ (fiber_size d q (soc_le H K) y)
  congr 1
  funext a
  rw [image_iff e q H K]
  exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hy⟩,h.2⟩⟩

def loss (M : Mat k j) := k - (imageSize M).log2

def missed (d : Domain A) (r : Nat) (H K : A → Prop) :=
  r - (sz d (soc (SumMem H K))).log2

theorem exact_loss (d : Domain A) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r) :
    missed d r H.val K.val = loss (matrix e q H K) := by
  obtain ⟨u,hu,he⟩ := dim_exists d (soc_base (H.property.1.join K.property.1))
    wbase (fun _ ha => ha.2) hw
  have h := image_size e q H K d
  rw [he,ht] at h
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(r-k) ≤ 2^u by rw [h]; exact Nat.le_mul_of_pos_right _ (sz_pos _
      (p := spans k j (matrix e q H K)) (d := vecDomain k) (spans_zero ..)))
  have hv : imageSize (matrix e q H K) = 2^(u-(r-k)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (r-k))
    rw [← h,← Nat.pow_add,Nat.add_sub_of_le le]
  rw [missed,loss,he,hv,Nat.log2_two_pow,Nat.log2_two_pow]
  omega

include e q in
theorem fiber_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hs : Domain (Fiber U P)) (f : Nat → Nat) :
    hs.sum (fun H => f (missed d r H.val K.val))*2^(k*j) =
      hs.card*matrices k j (fun N => f (loss N)) := by
  have hh := matrix_sum e q K d four hs (fun N => f (loss N))
  simpa only [← exact_loss e q _ K d hw ht kr] using hh


theorem fiber_pair_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j)
    (hs : Domain (Fiber U P)) (ks : Domain (Fiber U' P')) (f : Nat → Nat) :
    (hs.sum fun H => ks.sum (fun K => f (missed d r H.val K.val)))*2^(k*j) =
      hs.card*ks.card*matrices k j (fun N => f (loss N)) := by
  rw [hs.swap,← ks.mulRight]
  by_cases hh : ∃ H : Fiber U P, True
  · obtain ⟨H,_⟩ := hh
    have h1 : Base U := H.property.2.1 ▸ dbl_base H.property.1
    have h2 : Base P := H.property.2.2 ▸ soc_base H.property.1
    have wu (x : A) (h : U x) : W x := by
      rw [← H.property.2.1] at h
      exact (flag four H.property.1 _ h).2
    rw [Nat.mul_comm hs.card,Nat.mul_assoc,← ks.const]
    apply ks.congr
    intro K
    have h1' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
    have h2' : Base P' := K.property.2.2 ▸ soc_base K.property.1
    obtain ⟨e⟩ := basis_exists d (meet_base h1 h1') (fun _ hx => wu _ hx.1) hj
    obtain ⟨q⟩ := target_exists d (h2.join h2') (soc_le H K) hw ht kr
    exact fiber_law e q K d four hw ht kr hs f
  · have he (g : Fiber U P → Nat) : hs.sum g = 0 :=
      zero_all hs (fun H => (hh ⟨H,trivial⟩).elim)
    have hz : hs.card = 0 := he _
    simp only [he,hz,Nat.zero_mul,ks.const,Nat.mul_zero]

def fiberDomain (d : Domain A) (U P : A → Prop) : Domain (Fiber U P) :=
  restrict (predicates d) (realization U P)

theorem fiber_card (d : Domain A) (U P : A → Prop) :
    (fiberDomain d U P).card = lifts d U P := by
  have he := restrict_sum (predicates d) (realization U P) (fun _ => 1)
  exact he.symm

def matrixMean (k j : Nat) (f : Nat → Nat) : Rat :=
  (matrices k j (fun N => f (loss N)) : Rat) / ((2^(k*j) : Nat) : Rat)

theorem lift_mean (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j) (f : Nat → Nat) :
    (((fiberDomain d U P).sum fun H => (fiberDomain d U' P').sum
      (fun K => f (missed d r H.val K.val))) : Rat) =
      (lifts d U P : Rat)*lifts d U' P'*matrixMean k j f := by
  have h := fiber_pair_law d four hw ht kr hj (fiberDomain d U P) (fiberDomain d U' P') f
  rw [fiber_card,fiber_card] at h
  have he := congrArg (fun i : Nat => (i : Rat)) h
  simp only [Rat.natCast_mul] at he
  rw [matrixMean,Rat.div_def,← Rat.mul_assoc,← he,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),Rat.mul_one]

end
end Dicyclic.LiftMaps

end
section -- KernelLaw

/-! Conditional laws on an actual upper flag pair and on the two
matrices in the unconditioned experiment. -/
namespace Dicyclic.KernelLaw

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw
open Dicyclic.Tails Dicyclic.Variation
open scoped Classical
noncomputable section
variable {X Y : Type} {A : Type} [IntModule A] {S U T P P' : A → Prop}
variable {b b' c c' m n r j k : Nat}
set_option maxHeartbeats 600000

def rs (d : Domain X) := sum d.items
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) :=
  rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)

theorem sum_eq (l : List X) {f g : X → Rat} (h : ∀ x ∈ l, f x=g x) : sum l f = sum l g :=
  Rat.le_antisymm (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)
    (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)

theorem sum_zero (l : List X) : sum l (fun _ => 0) = 0 := by
  induction l <;> simp_all [sum,Rat.add_zero]

theorem sum_swap (l : List X) (v : List Y) (f : X → Y → Rat) :
    sum l (fun x => sum v (f x)) = sum v (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => simp [sum,sum_zero]
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem single (l : List X) (h : l.Nodup) (x : X) (hx : x ∈ l) (c : Rat) :
    sum l (fun y => if y=x then c else 0) = c := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|h
    · rw [sum,ite_eq_left (Eq.refl x),show sum l (fun y => if y=x then c else 0) = 0 from ?_,Rat.add_zero]
      exact Eq.trans (sum_eq l (fun y hy => ite_eq_right (fun (e : y=x) => hn (e ▸ hy)))) (sum_zero l)
    · rw [sum,ite_eq_right (fun (e : a=x) => hn (e.symm ▸ h)),Rat.zero_add,ih hd h]

theorem rs_eq (d : Domain X) {f g : X → Rat} (h : ∀ x, f x = g x) : rs d f = rs d g :=
  congrArg (rs d) (funext h)

theorem rs_nat (d : Domain X) (f : X → Nat) :
    rs d (fun x => (f x : Rat)) = (d.sum f : Rat) := by
  unfold rs Domain.sum
  induction d.items <;> simp_all [sum]

theorem sel_norm (d : Domain X) (s : X → Prop) (f : X → Rat) :
    sel d s f = rs d (fun x => (ind s x : Rat) * f x) := by
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [ind,hx]

theorem sel_const (d : Domain X) (s : X → Prop) (a : Rat) :
    sel d s (fun _ => a) = (sz d s : Rat)*a := by
  rw [sel_norm]
  change sum d.items (fun x => (ind s x : Rat)*a) = _
  rw [sum_right]
  exact congrArg (·*a) (rs_nat d _)

theorem sel_congr (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x=g x) :
    sel d s f = sel d s g := by
  apply rs_eq
  intro x
  split
  · exact h _ (by assumption)
  · rfl

theorem sel_mono (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x≤g x) :
    sel d s f ≤ sel d s g := by
  apply sum_mono
  intro x _
  split
  · exact h _ (by assumption)
  · exact Rat.le_refl

theorem sel_mul (d : Domain X) (s : X → Prop) (f : X → Rat) (a : Rat) :
    sel d s (fun x => a*f x) = a*sel d s f := by
  unfold sel rs
  rw [← sum_left]
  apply sum_eq
  intro x _
  split <;> simp

theorem sel_add (d : Domain X) (s : X → Prop) (f g : X → Rat) :
    sel d s (fun x => f x+g x) = sel d s f + sel d s g := by
  unfold sel rs
  rw [← sum_add]
  apply sum_eq
  intro x _
  split <;> simp only [Rat.add_zero]

theorem sel_swap (d : Domain X) (s : X → Prop) (e : Domain Y) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel d s (fun x => sel e t (f x)) = sel e t (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  rw [sum_swap]
  exact sum_eq _ (fun _ _ => sum_eq _ (fun _ _ => by rw [← Rat.mul_assoc,Rat.mul_comm _ (ind t _ : Rat),Rat.mul_assoc]))

theorem sel_cast (d : Domain X) (s : X → Prop) (f : X → Nat) :
    sel d s (fun x => (f x : Rat)) = (d.sum (fun x => if s x then f x else 0) : Rat) := by
  rw [← rs_nat]
  apply rs_eq
  intro x
  split <;> rfl

theorem sel_one (d : Domain X) (s : X → Prop) :
    sel d s (fun _ => 1) = (sz d s : Rat) := by rw [sel_const,Rat.mul_one]

theorem sel_event (d : Domain X) (s t : X → Prop) :
    sel d s (fun x => if t x then 1 else 0) = (sz d (fun x => s x ∧ t x) : Rat) := by
  rw [← sel_one]
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [hx]

theorem avg_unit (d : Domain X) (s : X → Prop) {f : X → Rat} (h : ∀ x, s x → 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg d s f ∧ avg d s f ≤ 1 := by
  by_cases hz : sz d s = 0
  · simp [avg,hz,Rat.div_def];decide
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hl := sel_mono d s (f := fun _ => 0) (g := f) (fun x hx => (h x hx).1)
  have hu := sel_mono d s (g := fun _ => 1) (f := f) (fun x hx => (h x hx).2)
  rw [sel_const,Rat.mul_zero] at hl
  rw [sel_one] at hu
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp
  · rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hl
  · rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hu

theorem avg_event (d : Domain X) (s t : X → Prop) :
    avg d s (fun x => if t x then 1 else 0) = RelativeFlags.prob d s t := by
  rw [avg,sel_event]
  rfl

theorem avg_constant (d : Domain X) (s : X → Prop) (a : Rat) (hp : 0 < sz d s) :
    avg d s (fun _ => a) = a := by
  rw [avg,sel_const,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

theorem avg_close (d : Domain X) (s : X → Prop) {f : X → Rat} {c ε : Rat}
    (h : ∀ x, s x → Close (f x) c ε) (hp : 0 < sz d s) : Close (avg d s f) c ε := by
  have hu := sel_mono d s (f := f) (g := fun _ => c+ε) (fun x hx => (h x hx).1)
  have hl := sel_mono d s (f := fun _ => c) (g := fun x => f x+ε) (fun x hx => (h x hx).2)
  rw [sel_const] at hu
  rw [sel_add,sel_const,sel_const] at hl
  have hs := Rat.natCast_pos.mpr hp
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm]
    exact hu
  · rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm ε,Rat.mul_comm c]
    exact hl


theorem unsigned_list (m : Nat) :
    (unsigned m).Nodup ∧ ∀ i, i ∈ unsigned m ↔ i ≤ m := by
  induction m with
  | zero => simp [unsigned]
  | succ m ih =>
    rw [unsigned,List.nodup_cons]
    simp only [ih.1,ih.2,List.mem_cons]
    exact ⟨⟨by omega,trivial⟩,fun i => by omega⟩

theorem sel_swap_sum (d : Domain X) (s : X → Prop) (l : List Y) (f : X → Y → Rat) :
    sel d s (fun x => sum l (f x)) = sum l (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  exact sum_swap _ _ _

theorem histogram (d : Domain X) (s : X → Prop) (v : X → Nat) (hv : ∀ x, s x → v x ≤ r)
    (f : Nat → Rat) :
    avg d s (fun x => f (v x)) = sum (unsigned r) (fun i =>
      f i * RelativeFlags.prob d s (fun x => v x = i)) := by
  have h : sel d s (fun x => f (v x)) = sel d s (fun x =>
      sum (unsigned r) (fun i => f i * (if v x=i then 1 else 0))) := by
    apply sel_congr
    intro x hx
    symm
    refine Eq.trans ?_ (single _ (unsigned_list r).1 _ ((unsigned_list r).2 _ |>.mpr (hv x hx)) _)
    apply sum_eq
    intro i _
    by_cases he : v x=i
    · subst i; simp [Rat.mul_one]
    · simp [he,Ne.symm he,Rat.mul_zero]
  rw [avg,h,sel_swap_sum]
  have he (i : Nat) : sel d s (fun x => if v x=i then 1 else 0) =
      (sz d (fun x => s x ∧ v x=i) : Rat) := by
    rw [← sel_one]
    apply rs_eq
    intro x
    by_cases hx : s x <;> simp [hx]
  simp only [sel_mul,he,RelativeFlags.prob,Rat.div_def,sum_right,← Rat.mul_assoc]

theorem tv_left {g h : Nat → Rat} {ε : Rat} (r : Nat)
    (ht : ∀ P : Nat → Prop,
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * h i) + ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    sum (unsigned r) (fun i => f i*g i) ≤ sum (unsigned r) (fun i => f i*h i) + ε := by
  let P i := h i ≤ g i
  letI (i : Nat) : Decidable (P i) := Classical.propDecidable _
  have h₀ := ht P
  have he : sum (unsigned r) (fun i => f i*g i - f i*h i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i - (if P i then 1 else 0)*h i) := by
    apply sum_mono
    intro i _
    by_cases hP : P i
    · rw [ite_eq_left hP]
      have aux (a b z : Rat) (h : b ≤ a) (hz : z ≤ 1) : z*a-z*b ≤ 1*a-1*b := by
        have := Rat.mul_le_mul_of_nonneg_right hz (show 0 ≤ a-b by grind);grind
      exact aux _ _ _ hP (hf i).2
    · rw [ite_eq_right hP]
      have aux (a b z : Rat) (h : ¬b ≤ a) (hz : 0 ≤ z) : z*a-z*b ≤ 0*a-0*b := by
        have := Rat.mul_le_mul_of_nonneg_left (show a ≤ b by grind) hz;grind
      exact aux _ _ _ hP (hf i).1
  rw [sum_sub,sum_sub] at he
  have aux (a b c d e : Rat) (h : a-b≤c-d) (h' : c≤d+e) : a≤b+e := by grind
  exact aux _ _ _ _ _ he h₀

theorem tv_weighted (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (v : X → Nat) (w : Y → Nat) (hv : ∀ x, s x → v x ≤ r) (hw : ∀ y, t y → w y ≤ r)
    {ε : Rat} (ht : ∀ P : Nat → Prop, Close (RelativeFlags.prob d s (fun x => P (v x)))
      (RelativeFlags.prob e t (fun y => P (w y))) ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Close (avg d s (fun x => f (v x))) (avg e t (fun y => f (w y))) ε := by
  have h₀ (P : Nat → Prop) := ht P
  have h₁ (P : Nat → Prop) := histogram d s v hv (fun i => if P i then 1 else 0)
  have h₂ (P : Nat → Prop) := histogram e t w hw (fun i => if P i then 1 else 0)
  simp only [avg_event] at h₁ h₂
  simp only [h₁,h₂] at h₀
  rw [histogram d s v hv,histogram e t w hw]
  exact ⟨tv_left _ (fun P => (h₀ P).1) hf,tv_left _ (fun P => (h₀ P).2) hf⟩

theorem sel_product (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel (prodDomain d e) (both s t) (fun a => f a.1 a.2) =
      sel d s (fun x => sel e t (f x)) := by
  let g (a : X × Y) := if both s t a then f a.1 a.2 else 0
  let o := prodDomain d e
  have eq (a : X × Y) : g a = sum o.items (fun z => (ind (fun w => w=z) a : Rat)*g z) := by
    refine Eq.trans (single _ o.distinct a (o.complete a) _).symm ?_
    apply sum_eq
    intro z _
    by_cases h : a=z
    · subst z;simp [ind,Rat.one_mul]
    · simp [ind,h,Ne.symm h]
  change sum o.items g = _
  have hr : sel d s (fun x => sel e t (f x)) =
      sum d.items (fun x => sum e.items (fun y => g (x,y))) := by
    apply sum_eq
    intro x _
    by_cases hx : s x
    · rw [ite_eq_left hx]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
    · rw [ite_eq_right hx,← sum_zero e.items]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
  rw [hr]
  have he : (fun x y => g (x,y)) = fun x y =>
      sum o.items (fun z => (ind (fun w => w=z) (x,y) : Rat)*g z) :=
    funext fun x => funext fun y => eq (x,y)
  rw [show (fun x => sum e.items fun y => g (x,y)) =
    (fun x => sum e.items fun y => sum o.items (fun z =>
      (ind (fun w => w=z) (x,y) : Rat)*g z)) from congrArg
      (fun f : X → Y → Rat => fun x => sum e.items (f x)) he]
  simp only [sum_swap e.items o.items]
  rw [sum_swap]
  apply sum_eq
  intro z _
  simp only [sum_right]
  change g z = rs d (fun x => rs e (fun y => (ind (fun w => w=z) (x,y) : Rat))) * g z
  simp only [rs_nat]
  rw [← product_sum d e o (ind (fun w => w=z)),← sz,sz_one]
  simp


def UnitTest (f : Nat → Rat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

/-- A uniform map to the k-space from a j-dimensional kernel. -/
def lastMap (f : Nat → Rat) (k j : Nat) :=
  avg (matDomain k j) (fun _ => True) (fun N => f (loss N))

def experiment (f : Nat → Rat) (k l c : Nat) :=
  avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))

def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t =>
  experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)

theorem last_unit {f : Nat → Rat} (hf : UnitTest f) (k : Nat) : UnitTest (lastMap f k) :=
  fun _ => avg_unit _ _ (fun _ _ => hf _)

theorem trial_unit {f : Nat → Rat} (hf : UnitTest f) (p : Params) : Test (trial p f) :=
  fun _ _ _ _ _ => avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem matrix_prob (r c : Nat) (P : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (fun _ => True) P = MatrixHit.prob r c P := by
  rw [RelativeFlags.prob,sz_full,mat_card,sz,mat_sum]
  simp only [true_and]
  rfl

theorem last_nat (f : Nat → Nat) (k j : Nat) :
    lastMap (fun x => (f x : Rat)) k j = matrixMean k j f := by
  rw [lastMap,avg,sz_full,mat_card,sel_cast,mat_sum]
  simp only [ite_true]
  rfl

def fixed (d : Domain A) (P P' : A → Prop) (b b' k : Nat) (f : Nat → Rat) :=
  avg (prodDomain (predicates d) (predicates d))
    (both (lower d P b) (lower d P' b'))
    (fun z => lastMap f k (sz d (Flags.meet z.1 z.2)).log2)

theorem fixed_unit (d : Domain A) (P P' : A → Prop) (b b' k : Nat) {f : Nat → Rat}
    (hf : UnitTest f) :
    0 ≤ fixed d P P' b b' k f ∧ fixed d P P' b b' k f ≤ 1 :=
  avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem full_meet (d : Domain A) (h : lower d P b S) (h' : lower d P' b' T) :
    commonRank d (Flags.meet P P') S T = (sz d (Flags.meet S T)).log2 := by
  have he : Flags.meet (Flags.meet S (Flags.meet P P')) (Flags.meet T (Flags.meet P P')) =
      Flags.meet S T := by
    funext a
    apply propext
    constructor
    · exact fun ha => ⟨ha.1.1,ha.2.1⟩
    · rintro ⟨ha,hb⟩
      have hx := And.intro (h.2.2.1 _ ha) (h'.2.2.1 _ hb)
      exact ⟨⟨ha,hx⟩,hb,hx⟩
  rw [commonRank,he]

/-- The cost of removing both full-rank conditions is independent of
the output dimension k and of the choice of the two upper spaces. -/
theorem fixed_error (d : Domain A) (p : Base P) (p' : Base P')
    (wp : ∀ x, P x → W x) (wp' : ∀ x, P' x → W x)
    (hp : sz d P = 2^c) (hp' : sz d P' = 2^c') (hm : sz d (Flags.meet P P') = 2^m)
    (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Close (fixed d P P' b b' k f) (experiment f k (c-b+(c'-b')) m) (q b+q b') := by
  have mc : m ≤ c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp];exact sz_mono (fun _ h => h.1))
  have mc' : m ≤ c' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp'];exact sz_mono (fun _ h => h.2))
  let o := prodDomain (predicates d) (predicates d)
  let s := both (lower d P b) (lower d P' b')
  let rank (z : (A → Prop) × (A → Prop)) := (sz d (Flags.meet z.1 z.2)).log2
  have hv (z) (hz : s z) : rank z ≤ m := by
    have he : ∀ x, Flags.meet z.1 z.2 x → Flags.meet P P' x :=
      fun _ h => ⟨hz.1.2.2.1 _ h.1,hz.2.2.2.1 _ h.2⟩
    obtain ⟨a,ha,hz'⟩ := InternalBounds.dim_exists d (meet_base hz.1.1 hz.2.1) (meet_base p p') he hm
    unfold rank
    rw [hz',Nat.log2_two_pow]
    exact ha
  have he (E : Nat → Prop) : Close (RelativeFlags.prob o s (fun z => E (rank z)))
      (RelativeFlags.prob (matDomain (c-b+(c'-b')) m) (fun _ => True)
        (fun M => E (nullity _ _ M))) (q b+q b') := by
    have h := common_error d (meet_base p p') p p' (fun _ h => h.1) (fun _ h => h.2)
      wp wp' hm (a := c-m) (b := c'-m)
      (by rw [Nat.add_sub_of_le mc,hp]) (by rw [Nat.add_sub_of_le mc',hp'])
      (show c-b ≤ m+(c-m) by omega) (show c'-b' ≤ m+(c'-m) by omega) E
    rw [show m+(c-m)-(c-b)=b by omega,show m+(c'-m)-(c'-b')=b' by omega] at h
    rw [matrix_prob]
    have eq : RelativeFlags.prob o s (fun z => E (rank z)) =
        commonProb d (Flags.meet P P') P P' b b' E := by
      unfold commonProb joint RelativeFlags.prob
      have heq : (fun z => s z ∧ E (rank z)) =
          (fun z => s z ∧ E (commonRank d (Flags.meet P P') z.1 z.2)) := by
        funext z
        by_cases hs : s z
        · rw [full_meet d hs.1 hs.2]
        · simp [hs]
      rw [heq]
    rw [eq]
    exact h
  exact tv_weighted o _ s _ rank _ hv (fun M _ => (nullity_spec _ _ M).1) he (last_unit hf k)

end
end Dicyclic.KernelLaw

end
section -- TestLimit

/-!
A first-moment tail bound and finite coordinate limits control all
tests taking values in [0,1] simultaneously. Odd parity equality thus
holds for arbitrary events and for the conditional success test.
-/
namespace Dicyclic.TestLimit

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.MomentLimit Dicyclic.KernelLaw Dicyclic.MomentReindex

theorem first_ge (i : Nat) : (2:Rat)^i ≤ Newton.g (i+1) 1 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [Newton.g,Rat.pow_succ]
    have := g_nn (i+1) 0
    grind

theorem large (L i : Nat) (hi : L < i) : 1 ≤ (Newton.g i 1 : Rat) * q L := by
  obtain _|j := i
  · omega
  have hh := Rat.le_trans (power_mono (by omega : L ≤ j)) (first_ge j)
  have he := Rat.mul_le_mul_of_nonneg_right hh (q_nn L)
  have hp := q_clear L
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at hp
  rwa [hp] at he

def part (μ : Law) (L : Nat) (f : Nat → Rat) :=
  sum (unsigned L) (fun k => μ.prob k * f k)

theorem part_eq (μ : Law) (L : Nat) (f : Nat → Rat) :
    part μ L f = μ.E (fun k => if k ≤ L then f k else 0) := by
  have e (k : Nat) : μ.prob k * f k =
      sum (unsigned μ.radius) (fun i => if k=i then μ.w i * f i else 0) := by
    have hh := singleton_u μ.radius k (fun i => μ.w i * f i)
    simp only [eq_comm (a:=k)]
    rw [hh,μ.coordinates]
    split <;> first | rfl | rw [Rat.zero_mul]
  simp only [part,e]
  rw [swap]
  unfold Law.E
  apply congrArg (sum _)
  funext i
  rw [singleton_u _ _ (fun _ => μ.w i * f i)]
  dsimp only
  split <;> first | rfl | rw [Rat.mul_zero]

theorem tail (μ : Law) (L : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Close (μ.E f) (part μ L f) (μ.M 1*q L) := by
  rw [part_eq]
  have hn := Rat.mul_nonneg (μ.M_nn 1) (q_nn L)
  constructor
  · rw [Law.M,← Law.E_mul,← Law.E_add]
    apply Law.E_mono;intro i
    split
    · have := Rat.mul_nonneg (g_nn i 1) (q_nn L);grind
    · rename_i h
      have := large L i (by omega)
      have := (hf i).2
      grind
  · have hh : μ.E (fun k => if k ≤ L then f k else 0) ≤ μ.E f := by
      apply Law.E_mono;intro i
      split
      · exact Rat.le_refl
      · exact (hf i).1
    grind


variable {μ ν : Nat → Law}

theorem truncate (h : MomentLaw.Growth μ) (ε : Rat) (he : 0 < ε) :
    ∃ L, ∀ J, L ≤ J → ∀ i f, UnitTest f → Close ((μ i).E f) (part (μ i) J f) ε := by
  obtain ⟨K,D,hK,h⟩ := h
  let C := K * (2:Rat)^(D*(1+1))
  have hp : 0 < C := Rat.mul_pos hK (Rat.pow_pos (by decide +kernel))
  obtain ⟨L,hL⟩ := q_small (ε/C) ((Rat.lt_div_iff hp).mpr (by grind))
  refine ⟨L,fun J hJ i f hf => (tail (μ i) J hf).enlarge ?_⟩
  have hu : (μ i).M 1 ≤ C := by
    have hh := h i 1
    rwa [show 3*1*1/4 = 0 by decide,Rat.pow_zero,Rat.mul_one] at hh
  have hh := (Rat.lt_div_iff hp).mp (hL J hJ)
  have := Rat.mul_le_mul_of_nonneg_right hu (q_nn J)
  grind

theorem uniform_part (h : ∀ k, Together (fun i => (μ i).prob k) (fun i => (ν i).prob k))
    (L : Nat) (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close (part (μ i) L f) (part (ν i) L f) ε := by
  have aux (k : Nat) (δ : Rat) (hd : 0 < δ) :
      ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f →
        Close ((μ i).prob k * f k) ((ν i).prob k * f k) δ := by
    obtain ⟨M,hM⟩ := h k δ hd
    refine ⟨M,fun i hi f hf => ?_⟩
    rw [Rat.mul_comm _ (f k),Rat.mul_comm _ (f k)]
    apply ((hM i hi).scale (hf k).1).enlarge
    have := Rat.mul_le_mul_of_nonneg_right (hf k).2 (Rat.le_of_lt hd)
    grind
  induction L generalizing ε with
  | zero =>
    simp only [part,unsigned,sum,Rat.add_zero]
    exact aux 0 ε he
  | succ L ih =>
    obtain ⟨N,hN⟩ := ih (ε/2) (by grind)
    obtain ⟨M,hM⟩ := aux (L+1) (ε/2) (by grind)
    refine ⟨N+M,fun i hi f hf => ?_⟩
    have h1 := hN i (by omega) f hf
    have h2 := hM i (by omega) f hf
    unfold part at *
    rw [unsigned,sum,sum]
    unfold Close at *
    grind

theorem uniform (ha : MomentLaw.Growth μ) (hb : MomentLaw.Growth ν)
    (h : ∀ k, Together (fun i => (μ i).prob k) (fun i => (ν i).prob k))
    (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close ((μ i).E f) ((ν i).E f) ε := by
  obtain ⟨L,hL⟩ := truncate ha (ε/3) (by grind)
  obtain ⟨J,hJ⟩ := truncate hb (ε/3) (by grind)
  obtain ⟨N,hN⟩ := uniform_part h (L+J) (ε/3) (by grind)
  refine ⟨N,fun i hi f hf => ?_⟩
  have hy := hL (L+J) (by omega) i f hf
  have hz := hJ (L+J) (by omega) i f hf
  exact ((hy.trans (hN i hi f hf)).trans hz.symm).enlarge (by grind)


variable {μ ν : Nat → Law} {r r' : Nat → Nat} {m s d : Nat}

theorem regular (p : Samples μ r m s) {f : Nat → Rat} (hf : UnitTest f) :
    Regular (fun i => (μ i).E f) := by
  have hg := MomentTail.growth p.counted
  have hp (k : Nat) := regular_points hg (fun t => (p.formula t).1) k
  intro ε he
  obtain ⟨L,hL⟩ := truncate hg (ε/3) (by grind)
  have ha : Regular (fun i => part (μ i) L f) := by
    unfold part
    simp only [Rat.mul_comm _ (f _)]
    exact MomentDom.sum_regular _ (fun k => NullLaw.regular_scale (hp k) (hf k).1)
  obtain ⟨N,hN⟩ := ha (ε/3) (by grind)
  refine ⟨N,fun i j hi hj => ?_⟩
  have h1 := hL L (Nat.le_refl _) i f hf
  have h2 := hL L (Nat.le_refl _) j f hf
  exact ((h1.trans (hN i j hi hj)).trans h2.symm).enlarge (by grind)

theorem odd_uniform (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1)
    (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ i, N ≤ i → ∀ f, UnitTest f → Close ((μ i).E f) ((ν i).E f) ε := by
  have h := moment_equality p q (ParityMatch.top_match d) (ParityMatch.bottom_match d)
  have ha := MomentTail.growth p.counted
  have hb := MomentTail.growth q.counted
  exact uniform ha hb (probabilities h ha hb) ε he

theorem odd_test (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1)
    {f : Nat → Rat} (hf : UnitTest f) :
    Together (fun i => (μ i).E f) (fun i => (ν i).E f) := by
  intro ε he
  obtain ⟨N,hN⟩ := odd_uniform p q ε he
  exact ⟨N,fun i hi => hN i hi f hf⟩

theorem odd_cut (p : Samples μ r (2*d+1) 0) (q : Samples ν r' (2*d+1) 1)
    {f : Nat → Rat} (hf : UnitTest f) :
    cut (fun i => (μ i).E f) = cut (fun i => (ν i).E f) :=
  (odd_test p q hf).cut_eq


end Dicyclic.TestLimit

end
section -- FlagScale

/-! Convert the centered weights of §4 to the actual pair counts. -/
namespace Dicyclic.FlagScale

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentWeights

def flagCount (n m b c : Nat) : Nat :=
  Flags.gauss n (c-m) * Flags.gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c)

def base (p : Params) (n : Nat) : Int :=
  let u : Int := (r p n / 2 : Nat)
  let v := u + p.d
  (u+1)*((r p n:Int)-u) + (v-m p+1)*((r p n:Int)-v)

def scale (p : Params) (n : Nat) : Rat := Q (-(base p n + base p n)) * recip n

theorem scale_pos (p : Params) (n : Nat) : 0 < scale p n :=
  Rat.mul_pos (Q_pos _) (recip_pos _)

def w (n m b c : Nat) := (c-m)*(n-(c-m)) + b*(c-b) + (b*(n+m-c)+2*(n+m)-b-c)

theorem weight {n m b c : Nat} (ha : m ≤ c) (hc : c ≤ n+m) (hb : b ≤ c) :
    (w n m b c : Int) = ((c:Int)-m+1)*((n:Int)+m-c) + ((b:Int)+1)*((n:Int)+m-b) := by
  unfold w
  have hg : c-m ≤ n := by omega
  have h : b ≤ b*(n+m-c)+2*(n+m) := by omega
  have hu : c ≤ b*(n+m-c)+2*(n+m)-b := by omega
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hg,Int.natCast_sub ha,Int.natCast_sub hb,Int.natCast_sub hu,
    Int.natCast_sub h,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hc,Int.natCast_add]
  grind

theorem shifted (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (w n (m p) (B p n i).toNat (C p n j).toNat : Int) =
      base p n - i*(i+p.A) - j*(j+p.C) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : m p ≤ (C p n j).toNat := by omega
  have h2 : (C p n j).toNat ≤ n+m p := by unfold r at hc;omega
  have h3 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  rw [weight h1 h2 h3,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg (by omega)]
  have hr : (r p n:Int) = 2*((r p n / 2:Nat):Int) + p.s := by omega
  rw [show (n:Int)+m p = (r p n:Int) by unfold r;omega]
  unfold B C base Params.A Params.C
  have he : (m p:Int) = 2*(p.d:Int)+p.e := by unfold m;omega
  rw [hr,he]
  grind


theorem gauss_as_Q {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (x : Int) :
    gauss a x = Q (x*(x+a)) := by
  have hs : 0 ≤ x*(x+a) := by
    by_cases hp : 0 < x
    · exact Int.mul_nonneg (by omega) (by omega)
    by_cases hn : x < 0
    · have he : 0 ≤ (-x)*(-(x+a)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at he
      exact he
    rw [show x=0 by omega,Int.zero_mul];omega
  unfold gauss
  rw [← Q_nat,Int.toNat_of_nonneg hs]

theorem one_flag (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) =
    Q (-(base p n)) * (gauss p.A i * gauss p.C j) *
      (flagFactor n (B p n i).toNat (C p n j).toNat (a p n j) * recip (p.gap i j)) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : (C p n j).toNat - m p ≤ n := by unfold r at hc;omega
  have h2 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  have hz := flag h1 h2 ((B p n i).toNat * (n + m p - (C p n j).toNat)
    + 2*(n+m p) - (B p n i).toNat - (C p n j).toNat)
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have hg' : p.gap i j = (C p n j).toNat - (B p n i).toNat := by
    unfold Params.gap
    unfold B C at *
    omega
  have hs := p.hs
  have hu := p.he
  rw [he,hg',← hz,gauss_as_Q (a:=p.A) (by unfold Params.A;omega) (by unfold Params.A;omega),
    gauss_as_Q (a:=p.C) (by unfold Params.C;omega) (by unfold Params.C;omega),
    ← Q_add,← Q_add,show -base p n+(i*(i+p.A)+j*(j+p.C)) =
        -(w n (m p) (B p n i).toNat (C p n j).toNat : Int) by
          rw [shifted p n i j hp hb hg hc hi]; omega]
  let r0 := w n (m p) (B p n i).toNat (C p n j).toNat
  let y := (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat)
  change y = Q (-(r0:Int)) * (y*q r0)
  rw [Q_neg,Q_nat]
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (q_pos r0))
  grind


theorem level (p : Params) (n : Nat) (i j u v : Int) (t : Nat) (hp : r p n % 2 = p.s)
    (hv : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    scale p n * finiteWeight p n i j u v t =
      (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) *
      (flagCount n (m p) (B p n u).toNat (C p n v).toNat : Rat) *
      chance n ((C p n j).toNat-m p) ((C p n v).toNat-m p) (p.h j v t) := by
  obtain ⟨a₁,a₂,h₁,h₂,hk,_,_⟩ := offset_id hp hv h1 h2
  obtain ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩ := hv
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have he' : a p n v = (C p n v).toNat-m p := by unfold a;omega
  have ht : valid p n i j u v t := ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩
  rw [finite_formula,ite_eq_left ht,one_flag p n i j hp b₁ (by omega) c₁ h1,
    one_flag p n u v hp b₂ (by omega) c₂ h2,← he,← he',intersection h₁ h₂ a₁ (by omega),
    show n-a p n j-(a p n v - p.h j v t) = p.k j v t by omega]
  rw [Params.mass,ite_eq_left ⟨h1,h2⟩,Params.bare,scale,
    show -(base p n + base p n) = -base p n + -base p n by omega,Q_add]
  have hh : ∀ x y : Rat, recip n * (x*(P n*y)) = x*y := by
    intro x y
    have := P_cancel n
    grind
  rw [Rat.mul_assoc (Q _ * Q _) (recip n),hh]
  grind


end Dicyclic.FlagScale

end
section -- FlagLaw

/-! Exact weighted law of a pair of flags at a level of the centered sum. -/
namespace Dicyclic.FlagLaw

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw Dicyclic.KernelLaw
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.FlagScale
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X A : Type} [IntModule A] {H K U V E P P' : A → Prop}
variable {b b' c c' l k h : Nat}

abbrev Pair (A : Type) := (A → Prop) × (A → Prop)
def pairsOf (d : Domain A) := prodDomain (predicates d) (predicates d)
def upper (d : Domain A) (E : A → Prop) (c : Nat) := subs d E W (2^c)
def upperPair (d : Domain A) (E : A → Prop) (c c' l : Nat) (z : Pair A) :=
  upper d E c z.1 ∧ upper d E c' z.2 ∧ sz d (Flags.meet z.1 z.2) = 2^l

def outerAvg (d : Domain A) (E : A → Prop) (b c b' c' l k : Nat) (f : Nat → Rat) :=
  avg (pairsOf d) (upperPair d E c c' l) (fun z => fixed d z.1 z.2 b b' k f)

def corrected (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) (f : Nat → Rat) :
    Kernel := fun i j u v t =>
  outerAvg d E (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat
    (p.cols j v t) (p.k j v t) f

theorem corrected_test (p : Params) (n : Nat) (d : Domain A) (E : A → Prop)
    {f : Nat → Rat} (hf : UnitTest f) : Test (corrected p n d E f) :=
  fun _ _ _ _ _ => avg_unit _ _ (fun _ _ => fixed_unit d _ _ _ _ _ hf)

/-- Simultaneous dimension and feasibility constraints at one level. -/
structure Level (n m b c b' c' l k : Nat) : Prop where
  bc : b ≤ c
  bc' : b' ≤ c'
  ml : m ≤ l
  lc : l ≤ c
  lc' : l ≤ c'
  kr : k ≤ n+m
  rank : c+c'-l = n+m-k

variable {n m : Nat}

theorem level_of_valid {p : Params} {i j u v : Int} {t : Nat}
    (hp : Variation.r p n % 2 = p.s) (hv : valid p n i j u v t)
    (hi : p.ok i j) (hu : p.ok u v) :
    Level n (Variation.m p) (B p n i).toNat (C p n j).toNat (B p n u).toNat
      (C p n v).toNat (p.cols j v t) (p.k j v t) := by
  obtain ⟨a₁,a₂,h₁,h₂,hk,g₁,g₂⟩ := offset_id hp hv hi hu
  unfold valid at hv
  have he : p.cols j v t = Variation.m p + p.h j v t := by
    unfold Params.cols Variation.m; omega
  unfold a at *
  constructor <;> omega

theorem upper_card (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) :
    sz (pairsOf d) (upperPair d E c c' l) =
      Flags.gauss n (c-m) * ways n (c-m) (c'-m) (l-m) := by
  obtain ⟨_,_,ml,lc,lc',kr,rank⟩ := g
  have mc : m ≤ c := by omega
  have cr : c ≤ n+m := by omega
  have hp := RelativeFlags.relative_count d e wbase we (fun _ hx => hx) me hw mc cr
  rw [Nat.add_sub_cancel] at hp
  rw [← hp,pairsOf,sz,sz,product_sum (predicates d) (predicates d),← Domain.mulRight]
  apply Domain.congr
  intro P
  by_cases hh : upper d E c P
  · rw [show ind (subs d E W (2^c)) P = 1 from ite_eq_left hh,Nat.one_mul]
    have ht := intersection_count d e hh.1 wbase hh.2.1 hh.2.2.1 (fun _ hx => hx)
      (show l-m ≤ c-m by omega) (show l-m ≤ c'-m by omega)
      (show c-m ≤ n by omega) (by omega)
      (by rw [me,Nat.pow_sub_mul_pow _ mc,hh.2.2.2]) (by rw [me,← Nat.pow_add,hw])
    rw [me,Nat.pow_sub_mul_pow _ ml,Nat.pow_sub_mul_pow _ (show m ≤ c' by omega)] at ht
    unfold ways
    rw [← ht]
    apply Domain.congr
    intro T
    have hc : Flags.meet T P = Flags.meet P T := funext fun _ => propext and_comm
    unfold upper at hh
    simp only [ind,upperPair,hc,and_iff_right hh,upper]
  · simp [ind,upperPair,hh,show ¬ subs d E W (2^c) P from hh,Domain.const]

theorem upper_pos (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) :
    0 < sz (pairsOf d) (upperPair d E c c' l) := by
  rw [upper_card d e we me hw g,ways]
  obtain ⟨_,_,ml,lc,lc',kr,rank⟩ := g
  repeat' first | apply Nat.mul_pos | exact Nat.two_pow_pos _ | exact Rat.natCast_pos.mp (positive (by omega))

theorem corrected_coupled {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) {f : Nat → Rat} (hf : UnitTest f) :
    Coupled p n (corrected p n d E f) (trial p f) := by
  intro i j u v t hv hi hu
  have g := level_of_valid hp hv hi hu
  obtain ⟨_,_,_,_,_,g₁,g₂⟩ := offset_id hp hv hi hu
  apply avg_close _ _ _ (upper_pos d e we me hw g)
  intro z hz
  rw [trial,show p.gap i j = (C p n j).toNat-(B p n i).toNat by omega,
    show p.gap u v = (C p n v).toNat-(B p n u).toNat by omega]
  exact fixed_error d hz.1.1 hz.2.1.1 hz.1.2.2.1 hz.2.1.2.2.1 hz.1.2.2.2
    hz.2.1.2.2.2 hz.2.2 g.bc g.bc' _ hf


def stratum (d : Domain A) (E : A → Prop) (b c b' c' l : Nat) (z : Pair A) :=
  classAt d E b c z.1 ∧ classAt d E b' c' z.2 ∧ sz d (Flags.meet (soc z.1) (soc z.2)) = 2^l

def upperOf (z : Pair A) : Pair A := (soc z.1,soc z.2)
def lowerOf (z : Pair A) : Pair A := (dbl z.1,dbl z.2)
def weightAt (d : Domain A) (r : Nat) (f : Nat → Nat) (z : Pair A) :=
  d.card / sz d z.1 * (d.card / sz d z.2 * f (missed d r z.1 z.2))
def cell (d : Domain A) (E : A → Prop) (r b c b' c' l : Nat) (f : Nat → Nat) :=
  (pairsOf d).sum (fun z => if stratum d E b c b' c' l z then weightAt d r f z else 0)

theorem split_flag (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) :
    (dbl H = U ∧ soc H = P ∧ classAt d E b c H) ↔
    (upper d E c P ∧ lower d P b U ∧ realization U P H) := by
  constructor
  · rintro ⟨rfl,rfl,hh,eh,hb,hc⟩
    exact ⟨⟨soc_base hh,fun x hx => ⟨eh x hx,we x hx⟩,fun _ hx => hx.2,hc⟩,
      ⟨dbl_base hh,by rintro _ rfl;exact (dbl_base hh).zero,flag four hh,hb⟩,hh,rfl,rfl⟩
  · rintro ⟨hp,hu,hh,rfl,rfl⟩
    exact ⟨rfl,rfl,hh,fun x hx => (hp.2.1 x hx).1,hu.2.2.2,hp.2.2.2⟩

theorem split_pair (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x)
    (x y z : Pair A) :
    (lowerOf z = y ∧ upperOf z = x ∧ stratum d E b c b' c' l z) ↔
    (upperPair d E c c' l x ∧ both (lower d x.1 b) (lower d x.2 b') y ∧
      both (realization y.1 x.1) (realization y.2 x.2) z) := by
  constructor
  · rintro ⟨rfl,rfl,h₁,h₂,hl⟩
    obtain ⟨a,b,u⟩ := (split_flag d four we).mp ⟨rfl,rfl,h₁⟩
    obtain ⟨a',b',u'⟩ := (split_flag d four we).mp ⟨rfl,rfl,h₂⟩
    exact ⟨⟨a,a',hl⟩,⟨b,b'⟩,u,u'⟩
  · rintro ⟨⟨a,a',hl⟩,⟨b,b'⟩,u,u'⟩
    obtain ⟨u₁,v₁,h₁⟩ := (split_flag d four we).mpr ⟨a,b,u⟩
    obtain ⟨u₂,v₂,h₂⟩ := (split_flag d four we).mpr ⟨a',b',u'⟩
    exact ⟨Prod.ext u₁ u₂,Prod.ext v₁ v₂,h₁,h₂,by rw [v₁,v₂];exact hl⟩

def perLift (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) :=
  (pairsOf d).sum (fun z => if both (realization y.1 x.1) (realization y.2 x.2) z
    then weightAt d r f z else 0)

theorem cell_split (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x)
    (r b c b' c' l : Nat) (f : Nat → Nat) :
    cell d E r b c b' c' l f =
      (pairsOf d).sum (fun x => if upperPair d E c c' l x then
        (pairsOf d).sum (fun y => if both (lower d x.1 b) (lower d x.2 b') y then
          perLift d r f x y else 0) else 0) := by
  let o := pairsOf d
  rw [cell,o.split o upperOf]
  apply o.congr
  intro x
  rw [o.split o lowerOf]
  have pull (p : Prop) (g : Pair A → Nat) :
      (if p then o.sum g else 0) = o.sum (fun z => if p then g z else 0) := by
    by_cases hp : p <;> simp [hp,Domain.const]
  rw [pull]
  apply o.congr
  intro y
  rw [perLift,pull,pull]
  apply o.congr
  intro z
  have combine (a b : Prop) [Decidable a] [Decidable b] (k : Nat) : (if a then (if b then k else 0) else 0) =
      if a ∧ b then k else 0 := by by_cases h : a <;> simp [h]
  simp only [combine,split_pair d four we]

theorem index (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) {r : Nat} (hw : sz d W = 2^r)
    (hp : upper d E c P) (hu : lower d P b U) (hh : realization U P H)
    (bc : b ≤ c) (cr : c ≤ r) : d.card / sz d H = 2^(2*r-b-c) := by
  rw [subgroup_size d hh.1,hh.2.2,hh.2.1,hp.2.2.2,hu.2.2.2,cardinal_square d four onto,hw,
    ← Nat.pow_add,← Nat.pow_add,show r+r=2*r-b-c+(c+b) by omega,Nat.pow_add]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

theorem perLift_restrict (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) :
    perLift d r f x y =
      (fiberDomain d y.1 x.1).sum fun H => (fiberDomain d y.2 x.2).sum fun K =>
        weightAt d r f (H.val,K.val) := by
  rw [perLift,pairsOf,product_sum (predicates d) (predicates d)]
  unfold fiberDomain
  rw [← InternalBounds.restrict_sum (predicates d) _ (fun H =>
    (Types.restrict (predicates d) (realization y.2 x.2)).sum fun K => weightAt d r f (H,K.val))]
  apply Domain.congr
  intro H
  rw [← InternalBounds.restrict_sum (predicates d) _ (fun K => weightAt d r f (H,K))]
  by_cases hh : realization y.1 x.1 H <;> simp [both,hh,Domain.const]


def multiplicity (r b c : Nat) := 2^(b*(r-c)+2*r-b-c)

theorem perLift_eval (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) (f : Nat → Nat)
    (x y : Pair A) (hx : upperPair d E c c' l x)
    (hy : both (lower d x.1 b) (lower d x.2 b') y) :
    (perLift d (n+m) f x y : Rat) =
      ((multiplicity (n+m) b c : Rat)*multiplicity (n+m) b' c') *
        lastMap (fun i => (f i : Rat)) k (sz d (Flags.meet y.1 y.2)).log2 := by
  obtain ⟨bc,bc',_,lc,lc',kr,rank⟩ := g
  have cr : c ≤ n+m := by omega
  have cr' : c' ≤ n+m := by omega
  have he : perLift d (n+m) f x y =
      2^(2*(n+m)-b-c) * 2^(2*(n+m)-b'-c') *
        ((fiberDomain d y.1 x.1).sum fun H => (fiberDomain d y.2 x.2).sum
          (fun K => f (missed d (n+m) H.val K.val))) := by
    rw [perLift_restrict,← Domain.mulLeft]
    apply Domain.congr
    intro H
    rw [← Domain.mulLeft]
    apply Domain.congr
    intro K
    rw [weightAt,index d four onto hw hx.1 hy.1 H.property bc cr,
      index d four onto hw hx.2.1 hy.2 K.property bc' cr',Nat.mul_assoc]
  have ht := RelativeFlags.sum_dim d hx.1.1 hx.2.1.1 hx.1.2.2.2 hx.2.1.2.2.2 hx.2.2
  rw [rank] at ht
  obtain ⟨j,_,hj⟩ := InternalBounds.dim_exists d (meet_base hy.1.1 hy.2.1) hy.1.1
    (fun _ a => a.1) hy.1.2.2.2
  rw [he,Rat.natCast_mul,lift_mean d four hw ht kr hj f,hj,Nat.log2_two_pow,last_nat,
    lift_card d hy.1.1 hx.1.1 hy.1.2.2.1 hx.1.2.2.1 onto hy.1.2.2.2 hx.1.2.2.2 hw,
    lift_card d hy.2.1 hx.2.1.1 hy.2.2.2.1 hx.2.1.2.2.1 onto hy.2.2.2.2 hx.2.1.2.2.2 hw]
  have hm {b c : Nat} (bc : b ≤ c) (cr : c ≤ n+m) :
      multiplicity (n+m) b c = 2^(b*(n+m-c))*2^(2*(n+m)-b-c) := by
    rw [multiplicity,← Nat.pow_add,show b*(n+m-c)+2*(n+m)-b-c =
      b*(n+m-c)+(2*(n+m)-b-c) by omega]
  rw [hm bc cr,hm bc' cr']
  simp only [Rat.natCast_mul]
  grind

theorem lower_size (d : Domain A) (hp : upper d E c P) (bc : b ≤ c) :
    sz (predicates d) (lower d P b) = Flags.gauss c b := by
  have z : Base (fun x : A => x=0) := ⟨rfl,by grind,by grind⟩
  have h := subspace_count d z hp.1 hp.2.2.1 (by rintro _ rfl; exact hp.1.zero)
    bc (by rw [sz_one,Nat.mul_one,hp.2.2.2])
  rw [sz_one,Nat.mul_one] at h
  exact h

theorem sel_average (d : Domain X) (s : X → Prop) (f : X → Rat) (hp : 0 < sz d s) :
    sel d s f = (sz d s : Rat)*avg d s f := by
  rw [avg,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

theorem lower_mass (d : Domain A) (hp : upper d E c P) (hp' : upper d E c' P')
    (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) (f : Nat → Rat) :
    sel (pairsOf d) (both (lower d P b) (lower d P' b'))
      (fun y => lastMap f k (sz d (Flags.meet y.1 y.2)).log2) =
    ((Flags.gauss c b : Rat)*Flags.gauss c' b') * fixed d P P' b b' k f := by
  rw [sel_average,pairsOf,product_size,lower_size d hp bc,lower_size d hp' bc',Rat.natCast_mul]
  · rfl
  rw [pairsOf,product_size,lower_size d hp bc,lower_size d hp' bc']
  exact Nat.mul_pos (Rat.natCast_pos.mp (positive bc)) (Rat.natCast_pos.mp (positive bc'))


theorem cell_eval (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) (f : Nat → Nat) :
    (cell d E (n+m) b c b' c' l f : Rat) =
      (flagCount n m b c : Rat)*flagCount n m b' c' * chance n (c-m) (c'-m) (l-m) *
      outerAvg d E b c b' c' l k (fun i => (f i : Rat)) := by
  let a := (multiplicity (n+m) b c : Rat)*multiplicity (n+m) b' c'
  let w := a*((Flags.gauss c b : Rat)*Flags.gauss c' b')
  let F (x : Pair A) := fixed d x.1 x.2 b b' k (fun i => (f i : Rat))
  have he : (cell d E (n+m) b c b' c' l f : Rat) =
      sel (pairsOf d) (upperPair d E c c' l) (fun x => w * F x) := by
    rw [cell_split d four we,← sel_cast]
    apply sel_congr
    intro x hx
    rw [← sel_cast]
    refine Eq.trans (sel_congr _ _ (perLift_eval d four onto hw g f x · hx ·)) ?_
    rw [sel_mul,lower_mass d hx.1 hx.2.1 g.bc g.bc',← Rat.mul_assoc]
  rw [he,sel_mul,sel_average _ _ F (upper_pos d e we me hw g),
    upper_card d e we me hw g,Rat.natCast_mul,← Rat.mul_assoc]
  apply congrArg (· * outerAvg d E b c b' c' l k (fun i => (f i : Rat)))
  have cr' : c'-m ≤ n := by
    obtain ⟨_,_,_,_,_,_,_⟩ := g
    omega
  have hx := Rat.mul_inv_cancel _ (Rat.ne_of_gt (positive cr'))
  simp only [w,a,multiplicity,chance,Rat.div_def,flagCount,Rat.natCast_mul]
  grind

theorem corrected_one {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) {i j u v : Int} {t : Nat}
    (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    corrected p n d E (fun _ => 1) i j u v t = 1 := by
  have g := level_of_valid hp hv hi hu
  have avg_eq {X : Type} (o : Domain X) (s : X → Prop) (f : X → Rat) (hs : 0 < sz o s)
      (h : ∀ x, s x → f x=1) : avg o s f = 1 := by
    rw [← avg_constant o s 1 hs]
    exact congrArg (· / (sz o s : Rat)) (sel_congr o s h)
  apply avg_eq _ _ _ (upper_pos d e we me hw g)
  intro x hx
  apply avg_eq
  · rw [product_size,lower_size d hx.1 g.bc,lower_size d hx.2.1 g.bc']
    exact Nat.mul_pos (Rat.natCast_pos.mp (positive g.bc)) (Rat.natCast_pos.mp (positive g.bc'))
  intro y _
  apply avg_constant
  rw [sz_full,mat_card]
  exact Nat.two_pow_pos _


theorem corrected_linear {p : Params} (d : Domain A) (E : A → Prop)
    {f g : Nat → Rat} {a : Rat} (hf : ∀ x, x ≤ Variation.r p n → f x=a*g x)
    {j v : Int} {t : Nat} (hk : p.k j v t ≤ Variation.r p n) (i u : Int) :
    corrected p n d E f i j u v t = a * corrected p n d E g i j u v t := by
  have lin {X : Type} (o : Domain X) (s : X → Prop) (y z : X → Rat)
      (he : ∀ x, s x → y x=a*z x) : avg o s y = a*avg o s z := by
    rw [avg,sel_congr o s he,sel_mul,avg,Rat.div_def,Rat.div_def,Rat.mul_assoc]
  apply lin
  intro x _
  apply lin
  intro y _
  apply lin
  intro M _
  exact hf _ (Nat.le_trans (Nat.sub_le _ _) hk)

def atLevel (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  valid p n i j u v t ∧ p.ok i j ∧ p.ok u v

def levelTest (p : Params) (n : Nat) (d : Domain A) (E : A → Prop)
    (f : Nat → Nat) : Kernel := fun i j u v t =>
  if atLevel p n i j u v t then
    (cell d E (Variation.r p n) (B p n i).toNat (C p n j).toNat (B p n u).toNat
      (C p n v).toNat (p.cols j v t) f : Rat)
  else 0

theorem mass_zero {p : Params} {i j u v : Int} {t : Nat}
    (hx : ¬ atLevel p n i j u v t) : finiteWeight p n i j u v t = 0 := by
  rw [finiteWeight]
  split
  next hv =>
    have he : ¬ (p.ok i j ∧ p.ok u v) := fun h => hx ⟨hv,h⟩
    rw [Params.mass,ite_eq_right he,Rat.zero_mul]
  next => rfl

theorem level_test {p : Params} (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) (f : Nat → Nat) (i j u v : Int) (t : Nat) :
    levelTest p n d E f i j u v t =
      scale p n * weightTest (finiteWeight p n)
        (corrected p n d E (fun i => (f i : Rat))) i j u v t := by
  rw [levelTest,weightTest,← Rat.mul_assoc]
  split
  next ha =>
    obtain ⟨hv,hi,hu⟩ := ha
    have g := level_of_valid hp hv hi hu
    rw [Variation.r,cell_eval d four onto e we me hw g f,level p n i j u v t hp hv hi hu,
      show p.cols j v t - Variation.m p = p.h j v t by unfold Params.cols Variation.m;omega]
    rfl
  next ha => rw [mass_zero ha,Rat.mul_zero,Rat.zero_mul]

end
end Dicyclic.FlagLaw

end
section -- FlagBox

/-! Reindex the weighted external law by the five centered indices.
Every feasible ordered subgroup pair lies in a unique cell. -/
namespace Dicyclic.FlagBox

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Cover Dicyclic.KernelLaw
open Dicyclic.InternalBounds
open Dicyclic.FlagLaw Dicyclic.FlagScale Dicyclic.NullLaw
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {X A T : Type} [IntModule A] [IntModule T] {z : A} {p : Params} {n : Nat}

def actual (p : Params) (n : Nat) (f : Nat → Rat) :=
  corrected p n (freeDomain (r p n)) (E0 n (m p)).val f

theorem actual_test (p : Params) (n : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Test (actual p n f) := corrected_test p n _ _ hf

theorem actual_coupled (hp : r p n % 2 = p.s) {f : Nat → Rat} (hf : UnitTest f) :
    Coupled p n (actual p n f) (trial p f) :=
  corrected_coupled (freeDomain (r p n)) (E0 n (m p)).property kernel_in_W
    (kernel_dim (n:=n) (m:=m p) _) (free_W _) hp hf

theorem signed_list (m : Nat) :
    (signed m).Nodup ∧ ∀ i, i ∈ signed m ↔ i.natAbs ≤ m := by
  induction m with
  | zero => simp [signed]
  | succ m ih =>
    simp only [signed,List.nodup_cons,List.mem_cons,ih.1,ih.2]
    exact ⟨⟨by omega,by omega,trivial⟩,fun i => by omega⟩

theorem box_single {L : Nat} {a b c d : Int} {s : Nat}
    (ha : a.natAbs ≤ L) (hb : b.natAbs ≤ L) (hc : c.natAbs ≤ L)
    (hd : d.natAbs ≤ L) (hs : s ≤ L) (w : Rat) :
    box L (fun i j u v t => if i=a ∧ j=b ∧ u=c ∧ v=d ∧ t=s then w else 0) = w := by
  have pull {Y : Type} (l : List Y) (p : Prop) [Decidable p] (g : Y → Rat) :
      sum l (fun y => if p then g y else 0) = if p then sum l g else 0 := by
    by_cases h : p <;> simp only [h,ite_true,ite_false,sum_zero]
  have one {Y : Type} [DecidableEq Y] (l : List Y) (hd : l.Nodup) (x : Y) (hx : x ∈ l) :
      sum l (fun y => if y=x then w else 0) = w := by
    refine Eq.trans ?_ (KernelLaw.single l hd x hx w)
    apply sum_eq
    intro y _
    by_cases h : y=x <;> simp [h]
  have splitAnd (a b : Prop) [Decidable a] [Decidable b] (x : Rat) :
      (if a ∧ b then x else 0) = if a then if b then x else 0 else 0 := by
    by_cases h : a <;> simp [h]
  have S := signed_list L
  have U := unsigned_list L
  simp only [box,splitAnd,pull,one _ U.1 _ ((U.2 _).mpr hs),one _ S.1 _ ((S.2 _).mpr hd),
    one _ S.1 _ ((S.2 _).mpr hc),one _ S.1 _ ((S.2 _).mpr hb),
    one _ S.1 _ ((S.2 _).mpr ha)]

theorem box_swap (L : Nat) (d : Domain X) (g : X → Kernel) :
    box L (fun i j u v t => rs d (fun x => g x i j u v t)) =
      rs d (fun x => box L (g x)) := by
  simp only [box,rs,sum_swap (unsigned L) d.items,sum_swap (signed L) d.items]

def belongs (p : Params) (n : Nat) (d : Domain A) (E : Point A) (z : Pair A)
    (i j u v : Int) (t : Nat) :=
  atLevel p n i j u v t ∧ stratum d E.val (Variation.B p n i).toNat (Variation.C p n j).toNat
    (Variation.B p n u).toNat (Variation.C p n v).toNat (p.cols j v t) z

theorem unique (d : Domain A) (E : Point A) (z : Pair A)
    {i j u v i' j' u' v' : Int} {t t' : Nat}
    (h : belongs p n d E z i j u v t) (h' : belongs p n d E z i' j' u' v' t') :
    i=i' ∧ j=j' ∧ u=u' ∧ v=v' ∧ t=t' := by
  have eq {x a b : Nat} (ha : x=2^a) (hb : x=2^b) : a=b := by
    have he := congrArg Nat.log2 (ha.symm.trans hb)
    rwa [Nat.log2_two_pow,Nat.log2_two_pow] at he
  have hi := eq h.2.1.2.2.1 h'.2.1.2.2.1
  have hj := eq h.2.1.2.2.2 h'.2.1.2.2.2
  have hu := eq h.2.2.1.2.2.1 h'.2.2.1.2.2.1
  have hv := eq h.2.2.1.2.2.2 h'.2.2.1.2.2.2
  have ht := eq h.2.2.2 h'.2.2.2
  have hv₁ := h.1.1
  have hv₂ := h'.1.1
  unfold valid Variation.B Variation.C at hv₁ hv₂
  unfold Variation.B at hi hu
  unfold Variation.C at hj hv
  obtain ⟨rfl,rfl,rfl,rfl⟩ : i=i' ∧ j=j' ∧ u=u' ∧ v=v' := by omega
  unfold Params.cols at ht
  exact ⟨rfl,rfl,rfl,rfl,by unfold Params.h at ht;omega⟩

theorem has_cell (d : Domain A) (E : Point A)
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E.val x → W x)
    (me : sz d E.val = 2^(m p)) (hw : sz d W = 2^(r p n))
    (hs : r p n % 2 = p.s) (z : Pair A) (hz : both (allowed E) (allowed E) z) :
    ∃ i j u v t, belongs p n d E z i j u v t := by
  have dim {S T : A → Prop} {a b : Nat} (s : sz d S = 2^a) (t : sz d T = 2^b)
      (st : ∀ x, S x → T x) : a ≤ b :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by rw [← s,← t];exact sz_mono st)
  obtain ⟨c,cr,hc⟩ := InternalBounds.dim_exists d (soc_base hz.1.1) wbase (fun _ x => x.2) hw
  obtain ⟨c',cr',hc'⟩ := InternalBounds.dim_exists d (soc_base hz.2.1) wbase (fun _ x => x.2) hw
  obtain ⟨b,bc,hb⟩ := InternalBounds.dim_exists d (dbl_base hz.1.1) (soc_base hz.1.1)
    (flag four hz.1.1) hc
  obtain ⟨b',bc',hb'⟩ := InternalBounds.dim_exists d (dbl_base hz.2.1) (soc_base hz.2.1)
    (flag four hz.2.1) hc'
  obtain ⟨l,lc,hl⟩ := InternalBounds.dim_exists d
    (meet_base (soc_base hz.1.1) (soc_base hz.2.1)) (soc_base hz.1.1) (fun _ x => x.1) hc
  have lc' := dim hl hc' (fun _ x => x.2)
  have ml := dim me hl (fun x h => ⟨⟨hz.1.2 x h,we x h⟩,hz.2.2 x h,we x h⟩)
  have hr := dim (RelativeFlags.sum_dim d (soc_base hz.1.1) (soc_base hz.2.1) hc hc' hl) hw
    (by rintro _ ⟨x,y,hx,hy,rfl⟩;exact wbase.plus hx.2 hy.2)
  let i : Int := (b:Int) - (r p n / 2 : Nat)
  let j : Int := (c:Int) - (r p n / 2 : Nat) - p.d
  let u : Int := (b':Int) - (r p n / 2 : Nat)
  let v : Int := (c':Int) - (r p n / 2 : Nat) - p.d
  let t := l - m p - (j + v - p.s - p.e).toNat
  have hh : m p + p.h j v t = l := by
    unfold Params.h t j v m at *
    omega
  have hcol : p.cols j v t = l := by unfold Params.cols;unfold m at hh;omega
  refine ⟨i,j,u,v,t,⟨?_,?_,?_⟩,?_⟩
  · unfold valid Variation.B Variation.C i j u v at *
    omega
  · unfold Params.ok i j; omega
  · unfold Params.ok u v; omega
  · rw [hcol,show (Variation.B p n i).toNat = b by unfold Variation.B i;omega,
      show (Variation.B p n u).toNat = b' by unfold Variation.B u;omega,
      show (Variation.C p n j).toNat = c by unfold Variation.C j;omega,
      show (Variation.C p n v).toNat = c' by unfold Variation.C v;omega]
    exact ⟨⟨hz.1.1,hz.1.2,hb,hc⟩,⟨hz.2.1,hz.2.2,hb',hc'⟩,hl⟩


theorem contribution (d : Domain A) (E : Point A)
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E.val x → W x)
    (me : sz d E.val = 2^(m p)) (hw : sz d W = 2^(r p n))
    (hs : r p n % 2 = p.s) (z : Pair A) (w : Rat) :
    box (r p n) (fun i j u v t => if belongs p n d E z i j u v t then w else 0) =
      if both (allowed E) (allowed E) z then w else 0 := by
  split
  next hz =>
    obtain ⟨a,b,c,q,s,h⟩ := has_cell d E four we me hw hs z hz
    obtain ⟨ha,hb,hc,hd,hs⟩ := in_box h.1.1 h.1.2.1 h.1.2.2
    refine Eq.trans ?_ (box_single ha hb hc hd hs w)
    apply congrArg (box _)
    funext i j u v t
    have e : belongs p n d E z i j u v t ↔ i=a ∧ j=b ∧ u=c ∧ v=q ∧ t=s :=
      ⟨fun h' => unique d E z h' h,by rintro ⟨rfl,rfl,rfl,rfl,rfl⟩;exact h⟩
    simp only [e]
  next hz =>
    have he (i j u v t) : ¬ belongs p n d E z i j u v t := by
      intro h
      exact hz ⟨⟨h.2.1.1,h.2.1.2.1⟩,h.2.2.1.1,h.2.2.1.2.1⟩
    simp only [box,he,ite_false,sum_zero]

theorem reindex_box (d : Domain A) (E : Point A)
    (four : ∀ x : A, W (x+x)) (we : ∀ x, E.val x → W x)
    (me : sz d E.val = 2^(m p)) (hw : sz d W = 2^(r p n))
    (hs : r p n % 2 = p.s) (f : Nat → Nat) :
    box (r p n) (levelTest p n d E.val f) =
    ((pairsOf d).sum (fun z => if both (allowed E) (allowed E) z then
      weightAt d (r p n) f z else 0) : Rat) := by
  let g (z : Pair A) : Kernel := fun i j u v t =>
    if belongs p n d E z i j u v t then (weightAt d (r p n) f z : Rat) else 0
  have he : levelTest p n d E.val f =
      fun i j u v t => rs (pairsOf d) (fun z => g z i j u v t) := by
    funext i j u v t
    by_cases h : atLevel p n i j u v t
    · rw [levelTest,ite_eq_left h,FlagLaw.cell,← rs_nat]
      apply rs_eq
      intro z
      simp only [g,belongs,h,true_and]
      split <;> rfl
    · simp [levelTest,g,belongs,h,rs,sum_zero]
  rw [he,box_swap _ _ g,← rs_nat]
  apply rs_eq
  intro z
  unfold g
  rw [contribution d E four we me hw hs]
  split <;> rfl

theorem moment_box (hs : r p n % 2 = p.s) (f : Nat → Nat) :
    (moment (n:=n) (m:=m p) (freeDomain (r p n)) f : Rat) =
    scale p n * box (r p n) (weightTest (finiteWeight p n)
      (actual p n (fun i => (f i : Rat)))) := by
  let d : Domain (Free (n+m p)) := freeDomain (n+m p)
  let E := E0 n (m p)
  have he : sz d E.val = 2^(m p) := kernel_dim (n:=n) (m:=m p) d
  have eq := reindex_box d E free_four kernel_in_W he (free_W d) hs f
  have hl := level_test d free_four free_onto E.property kernel_in_W he (free_W d) hs f
  rw [← box_left,show (fun i j u v t =>
        scale p n * weightTest (finiteWeight p n) (actual p n (fun i => (f i : Rat))) i j u v t) =
      levelTest p n d E.val f from funext fun i => funext fun j => funext fun u =>
        funext fun v => funext fun t => (hl i j u v t).symm]
  refine Eq.trans ?_ eq.symm
  apply congrArg (fun x : Nat => (x : Rat))
  rw [pairsOf,product_sum (predicates d) (predicates d)]
  unfold moment sample
  apply Domain.congr
  intro H
  by_cases hh : allowed E H
  · rw [ite_eq_left hh,← Domain.mulLeft]
    apply Domain.congr
    intro K
    by_cases hk : allowed E K
    · rw [ite_eq_left hk,ite_eq_left (show both (allowed E) (allowed E) (H,K) from ⟨hh,hk⟩)]
      rfl
    rw [ite_eq_right hk,ite_eq_right (fun h => hk h.2),Nat.mul_zero]
  · rw [ite_eq_right hh]
    simp [both,hh,Domain.const]

theorem one_box (hs : r p n % 2 = p.s) :
    (moment (n:=n) (m:=m p) (freeDomain (r p n)) (fun _ => 1) : Rat) =
    scale p n * box (r p n) (finiteWeight p n) := by
  rw [moment_box hs]
  apply congrArg (fun g => scale p n * box (r p n) g)
  funext i j u v t
  rw [weightTest]
  by_cases ha : atLevel p n i j u v t
  · let d : Domain (Free (n+m p)) := freeDomain (n+m p)
    have he : sz d (E0 n (m p)).val = 2^(m p) := kernel_dim (n:=n) (m:=m p) d
    have ho := corrected_one d (E0 n (m p)).property kernel_in_W he (free_W d) hs
      ha.1 ha.2.1 ha.2.2
    rw [show actual p n (fun _ => ((1:Nat):Rat)) i j u v t = 1 from ho,Rat.mul_one]
  rw [mass_zero ha,Rat.zero_mul]


theorem normalized (hs : r p n % 2 = p.s) {f : Nat → Nat} {g : Nat → Rat} {a : Nat}
    (ha : 0 < a) (hf : ∀ x, x ≤ r p n → (f x : Rat)=(a : Rat)*g x) :
    (moment (n:=n) (m:=m p) (freeDomain (r p n)) f : Rat) /
      (((moment (n:=n) (m:=m p) (freeDomain (r p n)) (fun _ => 1))*a : Nat) : Rat) =
      finiteMean p n (actual p n g) := by
  have ht : weightTest (finiteWeight p n) (actual p n (fun i => (f i : Rat))) =
      fun i j u v t => (a : Rat) * weightTest (finiteWeight p n) (actual p n g) i j u v t := by
    funext i j u v t
    rw [weightTest,weightTest]
    by_cases hx : atLevel p n i j u v t
    · have hk := (level_of_valid hs hx.1 hx.2.1 hx.2.2).kr
      have hl := corrected_linear (p:=p) (n:=n) (freeDomain (r p n)) (E0 n (m p)).val hf hk i u
      unfold actual
      rw [hl,← Rat.mul_assoc,Rat.mul_comm _ (a : Rat),Rat.mul_assoc]
    rw [mass_zero hx,Rat.zero_mul,Rat.zero_mul,Rat.mul_zero]
  rw [moment_box hs,ht,box_left,Rat.natCast_mul,one_box hs,finiteMean,Rat.div_def,Rat.div_def,
    Rat.inv_mul_rev,Rat.inv_mul_rev]
  have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt (scale_pos p n))
  have had := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr ha))
  grind

theorem external_law (hp : r p n % 2 = p.s) (proj : Projection z T)
    (h : OfType T n (m p)) (E : Domain T) (f : Nat → Nat) :
    (moment (n:=n) (m:=m p) (freeDomain (r p n)) f : Rat) /
      (((Presentation.E (model E))^2 : Nat) : Rat) =
      finiteMean p n (actual p n (fun i => (f i : Rat))) := by
  have he := normalized (f:=f) (g:=fun i => (f i : Rat)) hp (Nat.zero_lt_succ 0)
    (fun _ _ => by simp)
  rw [Nat.mul_one] at he
  rw [← moment_const proj h (freeDomain (r p n)) E]
  exact he

theorem external_mean (hp : r p n % 2 = p.s) (proj : Projection z T)
    (h : OfType T n (m p)) (E : Domain T) :
    pairProbability z ((presentation E).outside proj) = finiteMean p n (actual p n q) := by
  rw [outside_mean proj h (freeDomain (r p n)) E]
  apply normalized hp (Nat.two_pow_pos (r p n))
  intro x hx
  change ((2^(r p n-x) : Nat) : Rat) = _
  have he : (2^(r p n) : Nat) = 2^(r p n-x)*2^x := by
    rw [← Nat.pow_add,Nat.sub_add_cancel hx]
  rw [he,Rat.natCast_mul,Rat.mul_assoc,q_clear,Rat.mul_one]

end
end Dicyclic.FlagBox

end
section -- ProjectedLaw

/-! Conditional intersection law for the lower spaces of a pair of flags.
Projection to S/D' is made after replacing exact intersection by containment
only on the primed side. The error estimate is uniform in S. -/
namespace Dicyclic.ProjectedLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open Dicyclic.KernelLaw Dicyclic.NullLaw Dicyclic.Variation
open Dicyclic.IntersectionLimit Dicyclic.RelativeFlags
open Dicyclic.Tails (q q_nn q_one q_clear q_mono sum unsigned sum_left sum_right)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A X Y : Type} [IntModule A] {d : Domain A}
variable {S E D D' U V U' : A → Prop} {m n r t b b' c c' a j h N L : Nat} {x : Int}

def jointRank (d : Domain A) (U U' : A → Prop) := Nat.log2 (sz d (meet U' U))

theorem rank_spec (d : Domain A) (u : Base U) (v : Base U') (hu : sz d U = 2^b) :
    jointRank d U U' ≤ b ∧ sz d (meet U' U) = 2^(jointRank d U U') := by
  obtain ⟨k,hk,he⟩ := dim_exists d (meet_base v u) u (fun _ h => h.2) hu
  rw [jointRank,he,Nat.log2_two_pow]
  exact ⟨hk,rfl⟩

theorem dimensions (s : Base S) (v : Base D') (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha : sz d D' = 2^a) (hj : sz d (meet D D') = 2^j)
    (hu : transverse d D E S (2^b) U) (hv : subs d D' S (2^b') U') :
    let h := jointRank d U U' - j
    j ≤ jointRank d U U' ∧ h ≤ b-j ∧ h ≤ b'-a ∧ b'-a-h ≤ r-a-(b-j) := by
  have hi := common_dim d hu.2 de hj
  have pair := rank_spec d hu.1.1 hv.1 hu.1.2.2.2
  have hlow := sz_mono (d:=d) (p:=meet U D') (q:=meet U' U)
    (fun x hx => ⟨hv.2.1 x hx.2,hx.1⟩)
  rw [hi,pair.2,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hlow
  have hm := sum_dim d hv.1 hu.1.1 hv.2.2.2 hu.1.2.2.2 pair.2
  have hhi := sz_mono (d:=d) ((hv.1.join_le_iff hu.1.1 s).mpr ⟨hv.2.2.1,hu.1.2.2.1⟩)
  rw [hm,hr,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hhi
  have he := (quotient_intersection d hu.1.1 hv.1 v hv.2.1 hi (jointRank d U U'-j)).mp
    (by rw [Nat.sub_add_cancel hlow,pair.2])
  have hh := sz_mono (d:=d) (p:=meet U' (SumMem U D')) (q:=U') (fun _ hx => hx.1)
  rw [he,ha,← Nat.pow_add,hv.2.2.2,Nat.pow_le_pow_iff_right (by decide : 1<2)] at hh
  dsimp only
  omega

theorem projected_atom (s : Base S) (v : Base D') (vs : ∀ x, D' x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha : sz d D' = 2^a) (hj : sz d (meet D D') = 2^j)
    (hu : transverse d D E S (2^b) U) (ab : a ≤ b') (br : b' ≤ r) (h : Nat) :
    prob (predicates d) (subs d D' S (2^b')) (fun U' => jointRank d U U' - j = h) =
      atom (r-a) (b-j) (b'-a) h := by
  rw [prob,relative_count d v s vs ws ha hr ab br,atom]
  split
  · rename_i ok
    rw [GaussianProducts.chance,GaussianProducts.ways,
      ← quotient_law d s v vs ws de hr ha hj hu ab br ok.1 ok.2.1 ok.2.2]
    congr 3
    funext V
    apply propext
    by_cases hv : subs d D' S (2^b') V
    · have e := (rank_spec d hu.1.1 hv.1 hu.1.2.2.2).2
      have h0 := (dimensions s v de hr ha hj hu hv).1
      simp only [hv,true_and,e,pow_inj]
      omega
    · simp [hv]
  · rename_i hn
    have z : sz (predicates d) (fun V => subs d D' S (2^b') V ∧ jointRank d U V - j=h) = 0 := by
      apply zero_all
      intro V
      apply ite_eq_right
      rintro ⟨hv,rfl⟩
      exact hn (dimensions s v de hr ha hj hu hv).2
    rw [z,Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul]


def pairTest (d : Domain A) (t : Nat) (U V : A → Prop) := q (t * jointRank d U V)

theorem projected_mean (s : Base S) (v : Base D') (vs : ∀ x, D' x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha : sz d D' = 2^a) (hj : sz d (meet D D') = 2^j)
    (hu : transverse d D E S (2^b) U) (ab : a ≤ b') (br : b' ≤ r) (t : Nat) :
    avg (predicates d) (subs d D' S (2^b')) (pairTest d t U) =
      expect (r-a) (b-j) (b'-a) (shifted t j) := by
  let P := subs d D' S (2^b')
  let F := fun V => jointRank d U V - j
  have he (V : A → Prop) (hv : P V) : pairTest d t U V = shifted t j (F V) := by
    unfold pairTest shifted F
    rw [Nat.add_sub_of_le (dimensions s v de hr ha hj hu hv).1]
  have hF (V : A → Prop) (hv : P V) : F V ≤ r-a :=
    Nat.le_trans (dimensions s v de hr ha hj hu hv).2.2.1 (Nat.sub_le_sub_right br _)
  have h := histogram (predicates d) _ _ hF (shifted t j)
  unfold avg at h ⊢
  rw [sel_congr _ _ he,h,expect]
  apply KernelLaw.sum_eq
  intro i _
  rw [Rat.mul_comm,projected_atom s v vs ws de hr ha hj hu ab br]

theorem cost_bound (ab : a ≤ b) (h : N+m+b+1 ≤ r) : cost m r a b ≤ q N := by
  have hp : 0 < 2^(r-a)-1 := by have := Nat.lt_two_pow_self (n:=r-a); omega
  have he : 2^m*(2^(b-a)-1)*2^N ≤ 1*(2^(r-a)-1) := by
    have hle : 2^m*(2^(b-a)-1)*2^N ≤ 2^(m+(b-a)+N) := by
      rw [Nat.pow_add,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have hu := Nat.pow_le_pow_right (by decide : 0<2) (show m+(b-a)+N+1≤r-a by omega)
    rw [Nat.pow_succ] at hu
    have := Nat.two_pow_pos (m+(b-a)+N)
    omega
  have l := ratio_le hp (Nat.two_pow_pos _) he
  have z : ((1:Nat):Rat) / ((2^N:Nat):Rat) = q N := by
    rw [Rat.natCast_ofNat,← q_clear N,Rat.mul_comm,Rat.mul_div_cancel
      (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _)))]
  rwa [z] at l

theorem replaced (s : Base S) (v : Base D') (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha : sz d D' = 2^a) (hm : sz d E = 2^m)
    (hj : sz d (meet D D') = 2^j) (hu : transverse d D E S (2^b) U)
    (ab : a ≤ b') (br : N+m+b'+1 ≤ r)
    (hp : 0 < sz (predicates d) (transverse d D' E S (2^b'))) (t : Nat) :
    Close (avg (predicates d) (transverse d D' E S (2^b')) (pairTest d t U))
      (expect (r-a) (b-j) (b'-a) (shifted t j)) (q N) := by
  let P := subs d D' S (2^b')
  let T := transverse d D' E S (2^b')
  have hh (V) (hV : P V) : jointRank d U V ≤ b :=
    (rank_spec d hu.1.1 hV.1 hu.1.2.2.2).1
  have he (F : Nat → Prop) := replacement d v s de es ws ha hm hr ab (by omega)
    (by omega) hp (fun V => F (jointRank d U V))
  rw [← projected_mean s v (fun x hx => es x (de _ hx)) ws de hr ha hj hu ab (by omega)]
  have H := tv_weighted (predicates d) (predicates d) T P (jointRank d U) (jointRank d U)
    (fun V hV => hh V hV.1) hh he (power_test t)
  exact H.enlarge (cost_bound ab br)

def jTest (x : Int) (t L j : Nat) := q (t*j) * IntersectionLimit.R (x-j) t L

theorem at_common (s : Base S) (v : Base D') (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (de : ∀ x, D' x → E x)
    (hr : sz d S = 2^r) (ha : sz d D' = 2^a) (hm : sz d E = 2^m)
    (hj : sz d (meet D D') = 2^j) (hu : transverse d D E S (2^b) U)
    (hp : 0 < sz (predicates d) (transverse d D' E S (2^b')))
    (h1 : N+m ≤ b) (h2 : N+m ≤ b')
    (h3 : N+m+b ≤ r) (h4 : N+m+b'+1 ≤ r)
    (hx : (b:Int)+b'-r=x) (hL : 2*N+x.natAbs+m ≤ L) (t : Nat) :
    Close (avg (predicates d) (transverse d D' E S (2^b')) (pairTest d t U))
      (jTest x t L j) (65281*q N) := by
  have am := sz_mono (d:=d) de
  have ja := sz_mono (d:=d) (p:=meet D D') (q:=D') (fun _ h => h.2)
  rw [ha,hm,Nat.pow_le_pow_iff_right (by decide : 1<2)] at am
  rw [hj,ha,Nat.pow_le_pow_iff_right (by decide : 1<2)] at ja
  have hl : 2*N+(x-j).natAbs ≤ L := by omega
  have range : Range (r-a) (b-j) (b'-a) (x-j) N := by constructor <;> omega
  have h := ((range.uniform (power_test t) hl).scale (q_nn (t*j)))
  have h' := replaced s v es ws de hr ha hm hj hu (by omega) h4 hp t
  rw [shift] at h'
  apply (h'.trans h).enlarge
  have := Rat.mul_le_mul_of_nonneg_right (q_one (t*j)) (q_nn N)
  grind


theorem avg_eq (o : Domain X) (s : X → Prop) {f g : X → Rat}
    (he : ∀ x, s x → f x = g x) : avg o s f = avg o s g :=
  congrArg (· / (sz o s:Rat)) (sel_congr o s he)

theorem avg_mul (o : Domain X) (s : X → Prop) (f : X → Rat) (c : Rat) :
    avg o s (fun x => c*f x) = c*avg o s f := by
  rw [avg,sel_mul,avg,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem avg_comp (o : Domain X) (s : X → Prop) {f g : X → Rat} {ε : Rat}
    (h : ∀ x, s x → Close (f x) (g x) ε) (hp : 0 < sz o s) :
    Close (avg o s f) (avg o s g) ε := by
  have aux {f g : X → Rat} (h : ∀ x, s x → f x ≤ g x+ε) :
      avg o s f ≤ avg o s g+ε := by
    have h' := sel_mono o s (g:=fun x => g x + ε) h
    rw [sel_add,sel_const] at h'
    have p := Rat.natCast_pos.mpr hp
    apply Rat.le_of_mul_le_mul_right _ p
    rw [avg,avg,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p),
        Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm ε]
    exact h'
  exact ⟨aux fun x hx => (h x hx).1,aux fun x hx => (h x hx).2⟩

theorem avg_swap (o : Domain X) (s : X → Prop) (p : Domain Y) (t : Y → Prop)
    (f : X → Y → Rat) :
    avg o s (fun x => avg p t (f x)) = avg p t (fun y => avg o s (fun x => f x y)) := by
  simp only [avg,Rat.div_def]
  have hh (c : Rat) (f : X → Rat) : sel o s (fun x => f x*c) = c * sel o s f := by
    simp only [← sel_mul]
    exact sel_congr _ _ fun _ _ => Rat.mul_comm _ _
  have hk (c : Rat) (f : Y → Rat) : sel p t (fun x => f x*c) = c * sel p t f := by
    simp only [← sel_mul]
    exact sel_congr _ _ fun _ _ => Rat.mul_comm _ _
  rw [hh,hk,sel_swap]
  grind

def degree (d : Domain A) (r m c b : Nat) (D : A → Prop) :=
  let k := b+m-(sz d D).log2
  if k ≤ c then gauss (r-k) (c-k) else 0

theorem unflag (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (cr : c ≤ r)
    (b : Nat) (f : (A → Prop) → Rat) :
    sel (predicates d) (subs d E S (2^c)) (fun V =>
      sel (predicates d) (lower d V b) f) =
      rs (predicates d) (fun D => (degree d r m c b D : Rat) *
        sel (predicates d) (transverse d D E S (2^b)) f) := by
  let o := predicates d
  let p := subs d E S (2^c)
  let F (V U : A → Prop) := if p V ∧ lower d V b U then f U else 0
  let G (D U : A → Prop) := if transverse d D E S (2^b) U then
    (degree d r m c b D : Rat) * f U else 0
  have lhs : sel o p (fun V => sel o (lower d V b) f) =
      sum o.items (fun V => sum o.items (F V)) := by
    apply rs_eq
    intro V
    by_cases hv : p V
    · rw [ite_eq_left hv]
      exact rs_eq o fun U => by simp [F,hv]
    · simp [F,hv,KernelLaw.sum_zero]
  have rhs : rs o (fun D => (degree d r m c b D:Rat) *
        sel o (transverse d D E S (2^b)) f) = sum o.items (fun D => sum o.items (G D)) := by
    apply rs_eq
    intro D
    rw [← sel_mul]
    rfl
  rw [lhs,rhs,KernelLaw.sum_swap,KernelLaw.sum_swap o.items o.items G]
  apply KernelLaw.sum_eq
  intro U _
  have hc : sum o.items (fun V => F V U) =
      (sz o (fun V => p V ∧ lower d V b U) : Rat) * f U := by
        rw [← sel_const]
        apply KernelLaw.sum_eq
        intro V _
        unfold F
        split <;> grind
  rw [hc]
  by_cases hu : lower d S b U
  · have ht : transverse d (meet U E) E S (2^b) U :=
      ⟨⟨hu.1,fun _ h => h.1,hu.2.2.1,hu.2.2.2⟩,rfl⟩
    obtain ⟨a,_,ha⟩ := dim_exists d (meet_base hu.1 e) e (fun _ h => h.2) hm
    have eq : sz o (fun V => p V ∧ lower d V b U) = degree d r m c b (meet U E) := by
      rw [degree,ha,Nat.log2_two_pow]
      exact flags_through d e s es ws hm hr ha ht cr
    rw [eq]
    symm
    refine Eq.trans ?_ (KernelLaw.single _ o.distinct _ (o.complete (meet U E)) _)
    apply KernelLaw.sum_eq
    intro D _
    by_cases hd : D=meet U E
    · subst D; simp [G,ht]
    · have hn : ¬ transverse d D E S (2^b) U := fun h => hd h.2.symm
      simp [G,hn,hd]
  · have hz : sz o (fun V => p V ∧ lower d V b U) = 0 := by
      apply zero_all
      intro V
      apply ite_eq_right
      rintro ⟨hv,hu'⟩
      exact hu ⟨hu'.1,hu'.2.1,fun x h => hv.2.2.1 _ (hu'.2.2.1 _ h),hu'.2.2.2⟩
    have hn (D : A → Prop) : ¬ transverse d D E S (2^b) U :=
      fun h => hu ⟨h.1.1,by rintro _ rfl; exact h.1.1.zero,h.1.2.2⟩
    simp [hz,G,hn,KernelLaw.sum_zero]


def flagAvg (d : Domain A) (E S : A → Prop) (c b : Nat) (f : (A → Prop) → Rat) :=
  avg (predicates d) (subs d E S (2^c)) (fun V => avg (predicates d) (lower d V b) f)

def smooth (d : Domain A) (E S : A → Prop) (b : Nat) (f : (A → Prop) → Rat) (U : A → Prop) :=
  avg (predicates d) (transverse d (meet U E) E S (2^b)) f

theorem lower_size (d : Domain A) (v : Base V) (wv : ∀ x, V x → W x)
    (hv : sz d V = 2^c) (b : Nat) :
    sz (predicates d) (lower d V b) = gauss c b := by
  have h := FlagMoments.choose d (E:=fun x => x=0) (m:=0) (n:=c) ⟨rfl,by grind,by grind⟩
    v (by rintro _ rfl;exact v.zero) wv (sz_one d 0) (by rw [Nat.zero_add,hv]) b
  rwa [Nat.zero_add] at h

theorem flag_sel (ws : ∀ x, S x → W x)
    (d : Domain A) (E : A → Prop) (c b : Nat) (f : (A → Prop) → Rat) :
    flagAvg d E S c b f = sel (predicates d) (subs d E S (2^c)) (fun V =>
      sel (predicates d) (lower d V b) f) /
        ((sz (predicates d) (subs d E S (2^c)) : Rat) * gauss c b) := by
  unfold flagAvg
  rw [avg,sel_congr _ _ (g:=fun V => (gauss c b : Rat)⁻¹ * sel (predicates d) (lower d V b) f)
    (fun V hv => by
      rw [avg,lower_size d hv.1 (fun x hx => ws x (hv.2.2.1 x hx)) hv.2.2.2,
        Rat.div_def,Rat.mul_comm]),sel_mul,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem smoothed (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r) (cr : c ≤ r)
    (b : Nat) (f : (A → Prop) → Rat) :
    flagAvg d E S c b f = flagAvg d E S c b (smooth d E S b f) := by
  rw [flag_sel ws,flag_sel ws,unflag e s es ws hm hr cr,unflag e s es ws hm hr cr]
  congr 1
  apply rs_eq
  intro D
  apply congrArg (_ * ·)
  let P := transverse d D E S (2^b)
  let o := predicates d
  have he : sel o P (smooth d E S b f) = sel o P (fun _ => avg o P f) := by
    apply sel_congr
    intro U hu
    rw [smooth,hu.2]
  rw [he,sel_const]
  by_cases h : 0 < sz o P
  · rw [avg,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]
  · have hn : ∀ U, ¬ P U := fun U hu => h (sz_pos _ hu)
    rw [show sz o P=0 by omega,Rat.natCast_ofNat,Rat.zero_mul]
    exact Eq.trans (rs_eq o (fun U => ite_eq_right (hn U))) (KernelLaw.sum_zero _)

theorem gauss_pos (h : b ≤ c) : 0 < gauss c b :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (lower_gauss h)

theorem valid_flag (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (hm : sz d E = 2^m) (hr : sz d S = 2^r)
    (mc : m ≤ c) (cr : c ≤ r) (bc : b ≤ c) :
    0 < sz (predicates d) (subs d E S (2^c)) ∧
    ∀ V, subs d E S (2^c) V → 0 < sz (predicates d) (lower d V b) := by
  constructor
  · rw [relative_count d e s es ws hm hr mc cr]
    exact gauss_pos (by omega)
  · intro V hv
    rw [lower_size d hv.1 (fun x hx => ws x (hv.2.2.1 x hx)) hv.2.2.2]
    exact gauss_pos bc

structure Fit (d : Domain A) (E S : A → Prop) (m r c b : Nat) : Prop where
  e : Base E
  s : Base S
  es : ∀ x, E x → S x
  ws : ∀ x, S x → W x
  hm : sz d E = 2^m
  hr : sz d S = 2^r
  mc : m ≤ c
  cr : c ≤ r
  bc : b ≤ c

theorem Fit.positive (p : Fit d E S m r c b) :
    0 < sz (predicates d) (subs d E S (2^c)) ∧
    ∀ V, subs d E S (2^c) V → 0 < sz (predicates d) (lower d V b) :=
  valid_flag p.e p.s p.es p.ws p.hm p.hr p.mc p.cr p.bc

theorem Fit.comp (p : Fit d E S m r c b) {f g : (A → Prop) → Rat} {ε : Rat}
    (he : ∀ U, lower d S b U → Close (f U) (g U) ε) :
    Close (flagAvg d E S c b f) (flagAvg d E S c b g) ε := by
  refine avg_comp _ _ (fun V hv => avg_comp _ _ (fun U hu => he _ ?_) (p.positive.2 V hv)) p.positive.1
  exact ⟨hu.1,hu.2.1,fun x hx => hv.2.2.1 x (hu.2.2.1 x hx),hu.2.2.2⟩

def pairAvg (d : Domain A) (E S : A → Prop) (c b c' b' : Nat)
    (f : (A → Prop) → (A → Prop) → Rat) :=
  flagAvg d E S c b (fun U => flagAvg d E S c' b' (f U))

theorem pair_smooth (p : Fit d E S m r c b) (p' : Fit d E S m r c' b')
    (h1 : N+m ≤ b) (h2 : N+m ≤ b')
    (h3 : N+m+b ≤ r) (h4 : N+m+b'+1 ≤ r)
    (hx : (b:Int)+b'-r=x) (hL : 2*N+x.natAbs+m ≤ L) (t : Nat) :
    Close (pairAvg d E S c b c' b' (pairTest d t))
      (pairAvg d E S c b c' b' (fun U V => jTest x t L (commonRank d E U V))) (65281*q N) := by
  apply p.comp
  intro U hu
  rw [smoothed p.e p.s p.es p.ws p.hm p.hr p'.cr]
  apply p'.comp
  intro V hv
  let D := meet U E
  let D' := meet V E
  have v := meet_base hv.1 p.e
  obtain ⟨a,_,ha⟩ := dim_exists d v p.e (fun _ h => h.2) p.hm
  obtain ⟨j,_,hj⟩ := dim_exists d (meet_base (meet_base hu.1 p.e) v) v (fun _ h => h.2) ha
  have hU : transverse d D E S (2^b) U := ⟨⟨hu.1,fun _ h => h.1,hu.2.2⟩,rfl⟩
  have hV : transverse d D' E S (2^b') V := ⟨⟨hv.1,fun _ h => h.1,hv.2.2⟩,rfl⟩
  dsimp only
  rw [commonRank,hj,Nat.log2_two_pow]
  exact at_common p.s v p.es p.ws (fun _ h => h.2) p.hr ha p.hm hj hU
    (sz_pos _ hV) h1 h2 h3 h4 hx hL t


theorem avg_product (o : Domain X) (p : Domain Y) (s : X → Prop) (t : Y → Prop)
    (f : X → Y → Rat) :
    avg (prodDomain o p) (both s t) (fun z => f z.1 z.2) =
      avg o s (fun x => avg p t (f x)) := by
  have h (x : X) : avg p t (f x) = ((sz p t : Rat))⁻¹ * sel p t (f x) := by
    rw [avg,Rat.div_def,Rat.mul_comm]
  simp only [h]
  rw [avg,avg,sel_product,product_size,sel_mul,Rat.natCast_mul,
      Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  grind

theorem jTest_bound (x : Int) (t L j : Nat) : 0 ≤ jTest x t L j ∧ jTest x t L j ≤ 33 := by
  have h := bounds (x-j) (power_test t) L
  have hu := Rat.mul_le_mul_of_nonneg_right (q_one (t*j)) h.1
  have := q_one L
  exact ⟨Rat.mul_nonneg (q_nn _) h.1,by unfold jTest IntersectionLimit.R; grind⟩

theorem j_error (e : Base E) (u : Base U) (v : Base V)
    (eu : ∀ x, E x → U x) (ev : ∀ x, E x → V x)
    (wu : ∀ x, U x → W x) (wv : ∀ x, V x → W x)
    (hm : sz d E = 2^m) (hu : sz d U = 2^c) (hv : sz d V = 2^c')
    (mc : m ≤ c) (mc' : m ≤ c') (bc : b ≤ c) (bc' : b' ≤ c') (x : Int) (t L : Nat) :
    Close (avg (predicates d) (lower d U b) (fun T =>
      avg (predicates d) (lower d V b') (fun T' => jTest x t L (commonRank d E T T'))))
      (average (c-b+(c'-b')) m t x L) (33*(q b+q b')) := by
  let o := prodDomain (predicates d) (predicates d)
  let s := both (lower d U b) (lower d V b')
  let f := fun z : (A → Prop) × (A → Prop) => commonRank d E z.1 z.2
  let r := c-b+(c'-b')
  let k := KernelFlags.matDomain r m
  have h1 (z) (hz : s z) : f z ≤ m := by
    have hh := meet_base (meet_base hz.1.1 e) (meet_base hz.2.1 e)
    obtain ⟨j,hj,he⟩ := dim_exists d hh e (fun _ h => h.1.2) hm
    unfold f commonRank
    rw [he,Nat.log2_two_pow]
    exact hj
  have h2 (M) (_ : True) : nullity r m M ≤ m := (nullity_spec _ _ _).1
  have he (P : Nat → Prop) : Close (prob o s (fun z => P (f z)))
      (prob k (fun _ => True) (fun M => P (nullity r m M))) (q b+q b') := by
    rw [matrix_prob]
    have hh := common_error d e u v eu ev wu wv hm (a:=c-m) (b:=c'-m)
      (by rw [Nat.add_sub_of_le mc,hu]) (by rw [Nat.add_sub_of_le mc',hv])
      (show c-b ≤ m+(c-m) by omega) (show c'-b' ≤ m+(c'-m) by omega) P
    rw [show m+(c-m)-(c-b)=b by omega,show m+(c'-m)-(c'-b')=b' by omega] at hh
    exact hh
  let g := fun j => (1/33) * jTest x t L j
  have hg (j : Nat) : 0 ≤ g j ∧ g j ≤ 1 := by
    have := jTest_bound x t L j
    unfold g
    grind
  have h := (tv_weighted o k s (fun _ => True) f (nullity r m) h1 h2 he hg).scale
    (by decide +kernel : (0:Rat) ≤ 33)
  have hs (a : Rat) : 33*(1/33*a) = a := by grind
  unfold g at h
  rw [avg_mul,avg_mul,hs,hs,histogram k _ _ h2] at h
  have hm' : sum (unsigned m) (fun i => jTest x t L i * prob k (fun _ => True)
      (fun M => nullity r m M=i)) = average r m t x L := by
    apply KernelLaw.sum_eq
    intro i _
    rw [matrix_prob,Rat.mul_comm]
    rfl
  rw [hm'] at h
  rw [← avg_product (predicates d) (predicates d) (lower d U b) (lower d V b')
     (fun T T' => jTest x t L (commonRank d E T T'))]
  exact h

theorem estimate (p : Fit d E S m r c b) (p' : Fit d E S m r c' b')
    (h1 : N+m ≤ b) (h2 : N+m ≤ b')
    (h3 : N+m+b ≤ r) (h4 : N+m+b'+1 ≤ r)
    (hx : (b:Int)+b'-r=x) (hL : 2*N+x.natAbs+m ≤ L) (t : Nat) :
    Close (pairAvg d E S c b c' b' (pairTest d t))
      (average (c-b+(c'-b')) m t x L) (65347*q N) := by
  have hh : Close (pairAvg d E S c b c' b'
      (fun U V => jTest x t L (commonRank d E U V)))
      (average (c-b+(c'-b')) m t x L) (33*(q b+q b')) := by
    apply avg_close _ _ _ p.positive.1
    intro U hu
    simp only [flagAvg]
    rw [avg_swap (predicates d) (lower d U b) (predicates d) (subs d E S (2^c'))
      (fun T V => avg (predicates d) (lower d V b') (fun T' =>
        jTest x t L (commonRank d E T T')))]
    apply avg_close _ _ _ p'.positive.1
    intro V hv
    exact j_error p.e hu.1 hv.1 hu.2.1 hv.2.1 (fun x h => p.ws x (hu.2.2.1 _ h))
      (fun x h => p.ws x (hv.2.2.1 _ h)) p.hm hu.2.2.2 hv.2.2.2 p.mc p'.mc p.bc p'.bc x t L
  apply ((pair_smooth p p' h1 h2 h3 h4 hx hL t).trans hh).enlarge
  have := q_mono (show N ≤ b by omega)
  have := q_mono (show N ≤ b' by omega)
  grind


open Dicyclic.MarkedWeights Dicyclic.FlagMoments Dicyclic.MomentFinite

def condition (d : Domain A) (E : A → Prop) (n m t : Nat) : Condition :=
  fun g b g' b' => avg (predicates d) (marks d E (m+n) t)
    (fun S => pairAvg d E S (m+g) b (m+g') b' (pairTest d t))

theorem unit (d : Domain A) (E : A → Prop) (n m t : Nat) :
    conditional (condition d E n m t) := by
  intro g b g' b'
  unfold condition pairAvg flagAvg
  exact avg_unit _ _ (fun _ _ => avg_unit _ _ (fun _ _ => avg_unit _ _ (fun _ _ =>
    avg_unit _ _ (fun _ _ => avg_unit _ _ (fun _ _ => ⟨q_nn _,q_one _⟩)))))

theorem ambient_fit (p : Ambient d E n m) (h : marks d E (m+n) t S)
    {g : Nat} (hg : g ≤ n-t) (hb : b ≤ m+g) : Fit d E S m (m+n-t) (m+g) b :=
  ⟨p.forced,h.2.1,h.2.2.1,h.2.2.2.1,p.dim,h.2.2.2.2,Nat.le_add_right _ _,
     by have := (p.mark h).1; omega,hb⟩

theorem at_offset {s : Nat} {y : Int} (p : Ambient d E n m) (hs : (n+m)%2=s)
    (hxy : MomentWeights.Parity s t x y)
    (hx : 2*(N+m+1+m+t+a+x.natAbs) ≤ n)
    (hy : 2*(N+m+1+m+t+b+y.natAbs) ≤ n)
    (hL : 2*N+((x+y)/2).natAbs+m ≤ L) :
    Close (atOffset n m t (condition d E n m t) x a y b)
      (average (a+b) m t ((x+y)/2) L) (65347*q N) := by
  obtain ⟨fx,hx,_,_,hx'⟩ := large (N:=N+m+1) (a:=a) hs hxy.1 hx
  obtain ⟨fy,hy,_,_,hy'⟩ := large (N:=N+m+1) (a:=b) hs hxy.2 hy
  have dx := fx.dim
  have dy := fy.dim
  have tx := fx.2.2.2
  have ty := fy.2.2.2
  have ht := fx.1
  apply avg_close
  · intro S hS
    have h := estimate (ambient_fit p hS dx.1 (b:=low n m t x) (by omega))
      (ambient_fit p hS dy.1 (b:=low n m t y) (by omega))
      (N:=N) (by omega) (by omega) (by omega) (by omega) (x:=(x+y)/2) (by omega) hL t
    rw [show m+free n m t x a-low n m t x=a by omega,
        show m+free n m t y b-low n m t y=b by omega] at h
    exact h
  · rw [marks_count d p.forced p.incl p.dim p.rank]
    exact gauss_pos ht

theorem converges {B : Nat → Type} [∀ i, IntModule (B i)] {R : Nat → Nat}
    {o : ∀ i, Domain (B i)} {P : ∀ i, B i → Prop} {s : Nat}
    (p : ∀ i, Ambient (o i) (P i) (R i) m) (hs : ∀ i, (R i+m)%2=s)
    (hd : MomentDom.Diverges R) (t : Nat) :
    Converges R m s t (fun i => condition (o i) (P i) (R i) m t)
      (fun i x a y b => average (a+b) m t ((x+y)/2) i) := by
  intro x a y b hxy ε he
  obtain ⟨N,hN⟩ := q_small (ε/4096) (by grind)
  obtain ⟨u,hu⟩ := hd (2*(N+m+1+m+t+a+x.natAbs))
  obtain ⟨v,hv⟩ := hd (2*(N+m+1+m+t+b+y.natAbs))
  refine ⟨u+v+(2*N+((x+y)/2).natAbs+m),fun i hi => ?_⟩
  apply (at_offset (p i) (hs i) hxy (hu i (by omega)) (hv i (by omega))
    (L:=i) (by omega)).enlarge
  have := hN N (Nat.le_refl _)
  grind

end
end Dicyclic.ProjectedLaw

end
section -- FlagPairs

/-! Exact two-flag disintegration of the Gaussian moments before taking
the limit. Both lifts and both coset weights are retained in the count. -/
namespace Dicyclic.FlagPairs
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open Dicyclic.KernelLaw Dicyclic.MarkedWeights Dicyclic.FlagMoments
open Dicyclic.ProjectedLaw Dicyclic.NullLaw Dicyclic.MomentFinite Dicyclic.MomentTail
open Dicyclic.Tails (q q_clear sum unsigned sum_left sum_right)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {A X Y : Type} [IntModule A] {d : Domain A}
variable {S E U V U' V' H K : A → Prop} {m n r t b b' c c' g g' : Nat}

theorem sel_avg (o : Domain X) (s : X → Prop) (f : X → Rat) :
    sel o s f = (sz o s:Rat) * avg o s f := by
  by_cases h : 0 < sz o s
  · rw [avg,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]
  · have hn : ∀ x, ¬ s x := fun x hx => h (sz_pos _ hx)
    rw [show sz o s=0 by omega,Rat.natCast_ofNat,Rat.zero_mul]
    exact Eq.trans (rs_eq o (fun x => ite_eq_right (hn x))) (KernelLaw.sum_zero _)

theorem split (o : Domain X) (s : X → Prop) (l : List Y) (hl : l.Nodup)
    (t : Y → Prop) (p : Y → X → Prop) (F : X → Y) (f : X → Rat)
    (he : ∀ x y, t y ∧ p y x ↔ s x ∧ y=F x) (hf : ∀ x, s x → F x ∈ l) :
    sel o s f = sum l (fun y => if t y then sel o (p y) f else 0) := by
  have eq (y : Y) : (if t y then sel o (p y) f else 0) =
      sum o.items (fun x => if t y ∧ p y x then f x else 0) := by
    by_cases hy : t y
    · rw [ite_eq_left hy]
      exact rs_eq o (fun x => by simp [hy])
    · simp [hy,KernelLaw.sum_zero]
  simp only [eq]
  rw [KernelLaw.sum_swap]
  apply KernelLaw.sum_eq
  intro x _
  by_cases hx : s x
  · rw [ite_eq_left hx]
    refine Eq.trans (KernelLaw.single l hl (F x) (hf x hx) (f x)).symm ?_
    exact KernelLaw.sum_eq l fun y _ => by simp [he,hx]
  · simp [he,hx,KernelLaw.sum_zero]

def groupSum (d : Domain A) (E S : A → Prop) (m g b : Nat) (f : (A → Prop) → Rat) :=
  sel (predicates d) (tagged d E S m g b)
    (fun H => ((d.card / sz d H : Nat):Rat) * f H)

def fixedAvg (d : Domain A) (E S : A → Prop) (c b : Nat) (f : (A → Prop) → Rat) :=
  avg (predicates d) (subs d E S (2^c)) (fun V =>
    avg (predicates d) (lower d V b) (fun U =>
      avg (predicates d) (realization U V) f))

theorem split_flags (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (g b : Nat) (f : (A → Prop) → Rat) :
    sel (predicates d) (tagged d E S m g b) f =
    sel (predicates d) (subs d E S (2^(m+g))) (fun V =>
      sel (predicates d) (lower d V b) (fun U =>
        sel (predicates d) (realization U V) f)) := by
  let o := predicates d
  have step (V) (hv : subs d E S (2^(m+g)) V) :
      sel o (classAt d V b (m+g)) f =
      sel o (lower d V b) (fun U => sel o (realization U V) f) := by
    refine split o _ o.items o.distinct _ _ dbl f ?_ (fun _ _ => o.complete _)
    intro H U
    constructor
    · rintro ⟨hu,r,hd,hs⟩
      exact ⟨⟨r,fun x hx => (show soc H x from hs.symm ▸ hx).1,
        hd.symm ▸ hu.2.2.2,hs.symm ▸ hv.2.2.2⟩,hd.symm⟩
    · rintro ⟨⟨r,vh,hb,hc⟩,rfl⟩
      have he : V = soc H := eq_of_incl (fun x hx =>
        ⟨vh _ hx,h.2.2.2.1 _ (hv.2.2.1 _ hx)⟩) (hv.2.2.2.trans hc.symm)
      refine ⟨⟨dbl_base r,by rintro _ rfl; exact (dbl_base r).zero,?_,hb⟩,r,rfl,he.symm⟩
      rw [he]
      exact Flags.flag p.four r
  rw [← sel_congr o (subs d E S (2^(m+g))) step]
  refine split o _ o.items o.distinct _ _ soc f ?_ (fun _ _ => o.complete _)
  intro H V
  rw [← p.tag_iff h]
  grind


theorem selection (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (g b : Nat) (f : (A → Prop) → Rat) :
    sel (predicates d) (tagged d E S m g b) f =
      (gauss (n-t) g : Rat) * ((gauss (m+g) b : Rat) *
        (((2^(b*(n-g)):Nat):Rat) * fixedAvg d E S (m+g) b f)) := by
  rw [split_flags p h,sel_avg,FlagMoments.choose d p.forced h.2.1 h.2.2.1
    h.2.2.2.1 p.dim (p.mark h).2]
  apply congrArg (_ * ·)
  unfold fixedAvg
  rw [← avg_mul,← avg_mul]
  apply avg_eq
  intro V hv
  have wv : ∀ x, V x → W x := fun x hx => h.2.2.2.1 _ (hv.2.2.1 x hx)
  rw [sel_avg,lower_size d hv.1 wv hv.2.2.2]
  apply congrArg (_ * ·)
  rw [← avg_mul]
  apply avg_eq
  intro U hu
  have hl := lift_card d hu.1 hv.1 hu.2.2.1 wv p.onto hu.2.2.2 hv.2.2.2 p.rank
  rw [show m+n-(m+g)=n-g by omega] at hl
  rw [sel_avg,← hl]
  rfl

theorem group_formula (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (g b : Nat) (f : (A → Prop) → Rat) :
    groupSum d E S m g b f = (cellT n m t g b:Rat) * fixedAvg d E S (m+g) b f := by
  unfold groupSum
  by_cases ok : g ≤ n-t ∧ b ≤ m+g
  · let k := (n+m-b)+(n-g)
    have hh (H) (u : tagged d E S m g b H) : d.card / sz d H = 2^k := by
      rw [subgroup_size d u.1.1,u.1.2.2.1,u.1.2.2.2,cardinal_square d p.four p.onto,p.rank,
        ← Nat.pow_add,← Nat.pow_add,show m+n+(m+n) = k + (m+g+b) by unfold k;omega,
        Nat.pow_add]
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    rw [sel_congr _ _ (g:=fun H => ((2^k:Nat):Rat) * f H)
        (fun H hu => by rw [hh H hu]),sel_mul,selection p h,
      cellT,ite_eq_left ok,Nat.add_assoc (b*(n-g)),Nat.pow_add 2 (b*(n-g))]
    simp only [Rat.natCast_mul]
    unfold k
    grind
  · have hn (H) : ¬tagged d E S m g b H := fun hh => ok (p.tag_bounds h hh)
    simp [sel,rs,hn,KernelLaw.sum_zero,cellT,ok,Rat.zero_mul]

def event (S H K : A → Prop) : Rat := if ∀ x, soc (SumMem H K) x → S x then 1 else 0

theorem conditional_lifts (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (hv : subs d E S (2^c) V) (hv' : subs d E S (2^c') V')
    (hu : lower d V b U) (hu' : lower d V' b' U') :
    avg (predicates d) (realization U V) (fun H =>
      avg (predicates d) (realization U' V') (event S H)) = pairTest d t U U' := by
  let o := predicates d
  have ht : sz d W = 2^t * sz d S := by
    rw [p.rank,h.2.2.2.2,← Nat.pow_add,Nat.add_sub_of_le h.1]
  have hu0 : 0 < sz o (realization U V) := by
    change 0 < lifts d U V
    rw [lift_card d hu.1 hv.1 hu.2.2.1 (fun x hx => h.2.2.2.1 _ (hv.2.2.1 x hx))
      p.onto hu.2.2.2 hv.2.2.2 p.rank]
    exact Nat.two_pow_pos _
  have hu1 : 0 < sz o (realization U' V') := by
    change 0 < lifts d U' V'
    rw [lift_card d hu'.1 hv'.1 hu'.2.2.1 (fun x hx => h.2.2.2.1 _ (hv'.2.2.1 x hx))
      p.onto hu'.2.2.2 hv'.2.2.2 p.rank]
    exact Nat.two_pow_pos _
  have hj : sz d (meet U U') = 2^(jointRank d U U') := by
    rw [show meet U U'=meet U' U by funext x; simp [Flags.meet,and_comm]]
    exact (rank_spec d hu.1 hu'.1 hu.2.2.2).2
  rw [avg_swap]
  refine Eq.trans (avg_eq o _ (g:=fun _ => pairTest d t U U') ?_) (avg_constant _ _ _ hu1)
  intro K hK
  obtain ⟨H,hH⟩ := sz_iff.mp hu0
  have hcount := conditional_count d p.four h.2.1 h.2.2.2.1 hv.2.2.1 hv'.2.2.1
    (U:=U) (U':=U') ⟨H,hH⟩ ⟨K,hK⟩ (LiftMaps.fiberDomain d U V) hj ht
  rw [LiftMaps.fiber_card] at hcount
  have he : sz o (fun H => realization U V H ∧ ∀ x, soc (SumMem H K) x → S x) =
      sz (LiftMaps.fiberDomain d U V) (fun H => ∀ x, soc (SumMem H.val K) x → S x) := by
    refine Eq.trans ?_ (restrict_sum o (realization U V)
      (fun H => if ∀ x, soc (SumMem H K) x → S x then 1 else 0))
    apply o.congr
    intro Z
    rw [ind]
    split <;> split <;> grind
  unfold event
  rw [avg_event,RelativeFlags.prob,he,pairTest,Rat.div_def]
  have h1 := q_clear (t*jointRank d U U')
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hu0))
  have h3 := congrArg (fun n : Nat => (n:Rat)) hcount
  rw [Rat.natCast_mul] at h3
  unfold lifts at h3
  unfold o at *
  grind


theorem avg_fixed (o : Domain X) (s : X → Prop) (f : X → (A → Prop) → Rat)
    (d : Domain A) (E S : A → Prop) (c b : Nat) :
    avg o s (fun x => fixedAvg d E S c b (f x)) =
      fixedAvg d E S c b (fun K => avg o s (fun x => f x K)) := by
  unfold fixedAvg
  rw [avg_swap]
  apply avg_eq
  intro V _
  rw [avg_swap]
  apply avg_eq
  intro U _
  exact avg_swap o s _ _ _

theorem fixed_mul (d : Domain A) (E S : A → Prop) (c b : Nat) (a : Rat)
    (f : (A → Prop) → Rat) :
    fixedAvg d E S c b (fun H => a*f H) = a*fixedAvg d E S c b f := by
  simp only [fixedAvg,avg_mul]

theorem paired (p : Ambient d E n m) (h : marks d E (m+n) t S)
    (g b g' b' : Nat) :
    groupSum d E S m g b (fun H => groupSum d E S m g' b' (event S H)) =
    ((cellT n m t g b * cellT n m t g' b' : Nat) : Rat) *
      pairAvg d E S (m+g) b (m+g') b' (pairTest d t) := by
  have hh (H : A → Prop) := group_formula p h g' b' (event S H)
  simp only [group_formula p h g b,hh,fixed_mul]
  rw [Rat.natCast_mul,Rat.mul_assoc]
  apply congrArg (_ * ·)
  apply congrArg (_ * ·)
  apply avg_eq
  intro V hv
  apply avg_eq
  intro U hu
  rw [avg_fixed]
  apply avg_eq
  intro V' hv'
  apply avg_eq
  intro U' hu'
  rw [avg_swap]
  exact conditional_lifts p h hv hv' hu hu'

def one (d : Domain A) (E S : A → Prop) (f : (A → Prop) → Rat) :=
  rs (predicates d) (fun H => (restricted d E S H:Rat) * f H)

theorem one_formula (p : Ambient d E n m) (S : A → Prop) (f : (A → Prop) → Rat) :
    one d E S f = sum (unsigned n) (fun g => sum (unsigned (n+m)) (fun b =>
      groupSum d E S m g b f)) := by
  let o := predicates d
  let F (g b : Nat) (H : A → Prop) :=
    if tagged d E S m g b H then ((d.card / sz d H : Nat):Rat) * f H else 0
  have e (g : Nat) := KernelLaw.sum_swap (unsigned (n+m)) o.items (F g)
  change one d E S f = sum (unsigned n) (fun g => sum (unsigned (n+m))
    (fun b => sum o.items (F g b)))
  simp only [e]
  rw [KernelLaw.sum_swap]
  apply rs_eq
  intro H
  by_cases h : eligible E H ∧ (∀ x, soc H x → S x)
  · obtain ⟨a,k,ha,hk,hb,hc⟩ := p.dimensions h.1
    let v := ((d.card / sz d H : Nat):Rat) * f H
    have hg (g b : Nat) : F g b H = if b=k then (if g=a then v else 0) else 0 := by
      have ht : tagged d E S m g b H ↔ b=k ∧ g=a := by
        have := h.1.2
        have := h.2
        simp only [tagged,classAt,h.1.1,hb,hc,pow_inj]
        grind
      unfold F v
      rw [ht]
      split <;> grind
    have hz (g : Nat) := KernelLaw.single _ (unsigned_list (n+m)).1 k
      (((unsigned_list (n+m)).2 _).mpr hk) (if g=a then v else 0)
    rw [restricted,ite_eq_left h.2,w,ite_eq_left h.1]
    simp only [hg]
    apply Eq.trans (KernelLaw.single _ (unsigned_list n).1 a (((unsigned_list n).2 _).mpr ha) v).symm
    apply KernelLaw.sum_eq
    intro g _
    refine Eq.trans ?_ (Eq.trans (hz g).symm ?_)
    · grind
    · apply KernelLaw.sum_eq; intro j _; grind
  · have hz : restricted d E S H=0 := by unfold restricted w;split <;> grind
    have hn (g b) : ¬ tagged d E S m g b H := fun hh => h ⟨⟨hh.1.1,hh.1.2.1⟩,hh.2⟩
    simp [hz,F,hn,KernelLaw.sum_zero]

theorem incident_pair (d : Domain A) (E S : A → Prop) :
    (incidence d E S:Rat) = one d E S (fun H => one d E S (event S H)) := by
  unfold incidence weighted one
  rw [← rs_nat]
  apply rs_eq
  intro H
  rw [← rs_nat]
  unfold rs
  rw [← sum_left]
  apply KernelLaw.sum_eq
  intro K _
  simp only [Rat.natCast_mul,event,restricted]
  by_cases h : eligible E H ∧ eligible E K
  · split
    · rename_i hc
      have hs : ∀ x, soc H x → S x := fun x hx => hc x ⟨h.2.1.left_in x hx.1,hx.2⟩
      have ks : ∀ x, soc K x → S x := fun x hx => hc x ⟨h.1.1.right_in x hx.1,hx.2⟩
      rw [ite_eq_left hs,ite_eq_left ks]
      simp
    · simp
  · by_cases u : eligible E H
    · have v : ¬ eligible E K := fun e => h ⟨u,e⟩
      simp [w,v]
    · simp [w,u]


theorem group_swap (d : Domain A) (E S : A → Prop) (m g b : Nat) (l : List X)
    (f : (A → Prop) → X → Rat) :
    groupSum d E S m g b (fun H => sum l (f H)) =
      sum l (fun i => groupSum d E S m g b (fun H => f H i)) := by
  unfold groupSum
  simp only [← sum_left]
  exact sel_swap_sum _ _ _ _

theorem incidence_formula (p : Ambient d E n m) (h : marks d E (m+n) t S) :
    (incidence d E S : Rat) =
      sum (unsigned n) (fun g => sum (unsigned (n+m)) (fun b =>
      sum (unsigned n) (fun g' => sum (unsigned (n+m)) (fun b' =>
        ((cellT n m t g b * cellT n m t g' b' : Nat):Rat) *
          pairAvg d E S (m+g) b (m+g') b' (pairTest d t))))) := by
  rw [incident_pair,one_formula p]
  apply KernelLaw.sum_eq
  intro g _
  apply KernelLaw.sum_eq
  intro b _
  have e (H : A → Prop) := one_formula p S (event S H)
  simp only [e]
  rw [group_swap]
  apply KernelLaw.sum_eq
  intro g' _
  rw [group_swap]
  exact KernelLaw.sum_eq _ (fun b' _ => paired p h g b g' b')

theorem moment_raw (p : Ambient d E n m) (t : Nat) :
    (moment d E (m+n) t : Rat) = raw n m t (condition d E n m t) := by
  rw [p.marked_formula,← sel_cast,sel_congr _ _ (fun _ h => incidence_formula p h),raw]
  simp only [sel_swap_sum]
  apply KernelLaw.sum_eq
  intro g _
  apply KernelLaw.sum_eq
  intro b _
  apply KernelLaw.sum_eq
  intro g' _
  apply KernelLaw.sum_eq
  intro b' _
  rw [sel_mul,sel_avg,marks_count d p.forced p.incl p.dim p.rank,condition]
  simp only [Rat.natCast_mul]
  grind

theorem finite (p : Ambient d E n m) (t : Nat) :
    (MarkedWeights.law d E (m+n)).M t =
      raw n m t (condition d E n m t) / denom n m := by
  rw [p.moment_eq,moment_raw p]

theorem samples {B : Nat → Type} [∀ i, IntModule (B i)] {R : Nat → Nat}
    {o : ∀ i, Domain (B i)} {P : ∀ i, B i → Prop} {s : Nat}
    (p : ∀ i, Ambient (o i) (P i) (R i) m) (hs : ∀ i, (R i+m)%2=s)
    (hd : MomentDom.Diverges R) :
    MomentLimit.Samples (fun i => MarkedWeights.law (o i) (P i) (m+R i)) R m s :=
  ⟨hs,hd,fun t => ⟨_,fun i => finite (p i) t,fun _ => ProjectedLaw.unit _ _ _ _ _,
    converges p hs hd t⟩⟩

end
end Dicyclic.FlagPairs

end
section -- ParitySamples

/-! Parity of the limiting laws for actual exterior subgroups.
The conclusion holds for arbitrary diverging sequences in the two
parity classes and uniformly over all tests with values in [0,1]. -/
namespace Dicyclic.FlagPairs
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.Cover Dicyclic.MomentLaw Dicyclic.MomentLimit
open Dicyclic.Tails Dicyclic.Variation
open Dicyclic.CyclicLimits Dicyclic.InternalBounds
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {R R' : Nat → Nat} {s m n : Nat}
variable {A B : Type} [IntModule A] [IntModule B] {z : A}

theorem samples_free (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) :
    Samples (fun i => ActualLaw.law (R i) m) R m s :=
  samples (B:=fun i => Free (R i+m)) (o:=fun i => freeDomain (R i+m))
    (P:=fun i => (E0 (R i) m).val) (fun i => ActualLaw.ambient (R i) m) hs hd

theorem gaussian_limit (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) (t : Nat) :
    Regular (fun i => (ActualLaw.law (R i) m).M t) ∧
      cut (fun i => (ActualLaw.law (R i) m).M t) = cut (MomentSeries.quotient m s t) :=
  (samples_free hs hd).formula t

theorem parity_moments (hm : m = 2*n+1)
    (hs : ∀ i, (R i+m)%2=0) (hs' : ∀ i, (R' i+m)%2=1)
    (hd : MomentDom.Diverges R) (hd' : MomentDom.Diverges R') :
    Matched (fun i => ActualLaw.law (R i) m) (fun i => ActualLaw.law (R' i) m) := by
  subst m
  exact moment_equality (samples_free hs hd) (samples_free hs' hd')
    (ParityMatch.top_match n) (ParityMatch.bottom_match n)

theorem parity_laws (hm : m = 2*n+1)
    (hs : ∀ i, (R i+m)%2=0) (hs' : ∀ i, (R' i+m)%2=1)
    (hd : MomentDom.Diverges R) (hd' : MomentDom.Diverges R') (k : Nat) :
    Regular (fun i => (ActualLaw.law (R i) m).prob k) ∧
    Regular (fun i => (ActualLaw.law (R' i) m).prob k) ∧
    cut (fun i => (ActualLaw.law (R i) m).prob k) =
      cut (fun i => (ActualLaw.law (R' i) m).prob k) := by
  subst m
  exact law_equality (samples_free hs hd) (samples_free hs' hd')
    (ParityMatch.top_match n) (ParityMatch.bottom_match n) k

def exterior (p : Projection z B) (h : OfType B n m) (E : Domain B) (k : Nat) :=
  ((presentation E).outside p (fun H => (presentation E).outside p
    (fun K => if codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K) = k then 1 else 0)) : Rat)
    / (((Presentation.E (model E))^2 : Nat) : Rat)

theorem exterior_point (p : Projection z B) (h : OfType B n m) (E : Domain B) (k : Nat) :
    exterior p h E k = (ActualLaw.law n m).prob k := by
  have he : (fun x => point x k) = fun x => (((if x=k then 1 else 0):Nat):Rat) := by
    funext x
    unfold point
    split <;> rfl
  rw [Law.prob,he]
  exact (ActualLaw.external_test p h E (fun x => if x=k then 1 else 0)).symm



/-- Opposite parities, with the two free ranks allowed to grow independently. -/
theorem opposite (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → (i+m)%2=0 → (j+m)%2=1 →
      ∀ f, KernelLaw.UnitTest f →
        Close ((ActualLaw.law i m).E f) ((ActualLaw.law j m).E f) ε := by
  subst m
  let m := 2*n+1
  let bad (k : Nat) (a : Nat × Nat) := k ≤ a.1 ∧ k ≤ a.2 ∧
    (a.1+m)%2=0 ∧ (a.2+m)%2=1 ∧
    ¬(∀ f, KernelLaw.UnitTest f →
        Close ((ActualLaw.law a.1 m).E f) ((ActualLaw.law a.2 m).E f) ε)
  apply Classical.byContradiction
  intro hn
  have hb (k : Nat) : ∃ a, bad k a := by
    apply Classical.byContradiction
    intro h
    refine hn ⟨k,fun i j hi hj si sj => ?_⟩
    exact Classical.byContradiction fun hf => h ⟨(i,j),hi,hj,si,sj,hf⟩
  let F (k : Nat) := Classical.choose (hb k)
  have hh (k : Nat) : bad k (F k) := Classical.choose_spec (hb k)
  have p := samples_free (R:=fun k => (F k).1) (m:=m) (s:=0) (fun k => (hh k).2.2.1)
    (fun l => ⟨l,fun i hi => Nat.le_trans hi (hh i).1⟩)
  have q := samples_free (R:=fun k => (F k).2) (m:=m) (s:=1) (fun k => (hh k).2.2.2.1)
    (fun l => ⟨l,fun i hi => Nat.le_trans hi (hh i).2.1⟩)
  obtain ⟨N,hN⟩ := TestLimit.odd_uniform p q ε he
  exact (hh N).2.2.2.2 (hN _ (Nat.le_refl _))

/-- Uniform Cauchy bound over all ranks and all bounded tests of the defect.
The two ranks can have either parity. -/
theorem all_ranks (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → ∀ f, KernelLaw.UnitTest f →
      Close ((ActualLaw.law i m).E f) ((ActualLaw.law j m).E f) ε := by
  obtain ⟨N,hN⟩ := opposite hm (ε/2) (by grind)
  refine ⟨N,fun i j hi hj f hf => ?_⟩
  by_cases a : (i+m)%2=0
  · by_cases b : (j+m)%2=1
    · exact (hN i j hi hj a b f hf).enlarge (by grind)
    · exact ((hN i (i+1) hi (by omega) a (by omega) f hf).trans
        (hN j (i+1) hj (by omega) (by omega) (by omega) f hf).symm).enlarge (by grind)
  · by_cases b : (j+m)%2=0
    · exact (hN j i hj hi b (by omega) f hf).symm.enlarge (by grind)
    · exact ((hN (i+1) i (by omega) hi (by omega) (by omega) f hf).symm.trans
        (hN (i+1) j (by omega) hj (by omega) (by omega) f hf)).enlarge (by grind)

def eventProbability (p : Projection z B) (h : OfType B n m) (E : Domain B)
    (P : Nat → Prop) :=
  ((presentation E).outside p (fun H => (presentation E).outside p (fun K =>
    if P (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K))
    then 1 else 0)) : Rat) / (((Presentation.E (model E))^2 : Nat) : Rat)

def eventTest (P : Nat → Prop) (x : Nat) : Rat := if P x then 1 else 0

theorem event_unit (P : Nat → Prop) : KernelLaw.UnitTest (eventTest P) := by
  intro k
  unfold eventTest
  split <;> decide +kernel

theorem event_eq (p : Projection z B) (h : OfType B n m) (E : Domain B) (P : Nat → Prop) :
    eventProbability p h E P = (ActualLaw.law n m).E (eventTest P) := by
  have e : eventTest P = fun x => (((if P x then 1 else 0):Nat):Rat) := by
    funext x
    unfold eventTest
    split <;> rfl
  rw [e]
  exact (ActualLaw.external_test p h E (fun x => if P x then 1 else 0)).symm

/-- A single cutoff works for every defect event on two independent
ordered exterior subgroups, over all actual presentations of each type. -/
theorem exterior_uniform (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j →
      ∀ {A B C D : Type} [IntModule A] [IntModule B] [IntModule C] [IntModule D]
        {z : A} {w : C} (p : Projection z B) (p' : Projection w D)
        (h : OfType B i m) (h' : OfType D j m) (E : Domain B) (E' : Domain D) (P : Nat → Prop),
        Close (eventProbability p h E P) (eventProbability p' h' E' P) ε := by
  obtain ⟨N,hN⟩ := all_ranks hm ε he
  refine ⟨N,fun i j hi hj => ?_⟩
  intros A B C D _ _ _ _ z w p p' h h' E E' P
  rw [event_eq,event_eq]
  exact hN i j hi hj _ (event_unit P)

theorem exterior_success (hm : m=2*n+1) (ε : Rat) (he : 0 < ε) :
    ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j →
      ∀ {A B C D : Type} [IntModule A] [IntModule B] [IntModule C] [IntModule D]
        {z : A} {w : C} (p : Projection z B) (p' : Projection w D)
        (_ : OfType B i m) (_ : OfType D j m) (E : Domain B) (E' : Domain D),
        Close (pairProbability z ((presentation E).outside p))
          (pairProbability w ((presentation E').outside p')) ε := by
  obtain ⟨N,hN⟩ := all_ranks hm ε he
  refine ⟨N,fun i j hi hj => ?_⟩
  intros A B C D _ _ _ _ z w p p' h h' E E'
  rw [ActualLaw.external_q p h E,ActualLaw.external_q p' h' E']
  exact hN i j hi hj q (fun _ => ⟨q_nn _,q_one _⟩)


/-- Direct L4 statement for the ordered pairs used in the group model. -/
def exteriorMoment (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) :=
  ((presentation E).outside p (fun H => (presentation E).outside p (fun K =>
    Flags.gauss (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)) t)) : Rat)
    / (((Presentation.E (model E))^2 : Nat) : Rat)

theorem exterior_moment_eq (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) :
    exteriorMoment p h E t = (ActualLaw.law n m).M t := by
  simp only [Law.M,GaussianProducts.newton]
  exact (ActualLaw.external_test p h E (fun x => Flags.gauss x t)).symm

theorem exterior_limit {A B : Nat → Type} [∀ i, IntModule (A i)] [∀ i, IntModule (B i)]
    {z : ∀ i, A i} (p : ∀ i, Projection (z i) (B i))
    (h : ∀ i, OfType (B i) (R i) m) (E : ∀ i, Domain (B i))
    (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) (t : Nat) :
    Regular (fun i => exteriorMoment (p i) (h i) (E i) t) ∧
    cut (fun i => exteriorMoment (p i) (h i) (E i) t) = cut (MomentSeries.quotient m s t) := by
  simp only [exterior_moment_eq]
  exact gaussian_limit hs hd t

theorem exterior_bound (p : Projection z B) (h : OfType B n m) (E : Domain B) (t : Nat) :
    exteriorMoment p h E t * 2^(3*t*t/4) ≤ 262144 * 2^((m+4)*(t+1)) := by
  rw [exterior_moment_eq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ((ActualLaw.ambient n m).uniform t)
    (pow_nn _)) (MomentTail.envelope_bound n m t)

end
end Dicyclic.FlagPairs

end
section -- ActualTests

/-!
Uniform total variation on exterior subgroups. This identifies the
positive-series experiment with the limiting law for every rational
test in [0,1], including indicators of arbitrary subsets and the mean
of q^X. Finite mass and tightness give the countable probability sum.
-/
namespace Dicyclic.ActualTests

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.KernelLaw Dicyclic.ActualLaw Dicyclic.FlagBox

theorem rat_clear {x : Rat} (hx : 0 ≤ x) : (x.num.toNat:Rat) = (x.den:Rat)*x := by
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
  have he := Rat.div_mul_cancel (a := (x.num:Rat))
    (Rat.ne_of_gt (Rat.natCast_pos.mpr x.den_pos))
  rw [h] at he
  rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx),Rat.mul_comm]
  exact he.symm

theorem clear {f : Nat → Rat} (hf : UnitTest f) (n : Nat) :
    ∃ (a : Nat) (g : Nat → Nat), 0 < a ∧ ∀ x, x ≤ n → (g x:Rat) = (a:Rat)*f x := by
  induction n with
  | zero => exact ⟨(f 0).den,fun _ => (f 0).num.toNat,(f 0).den_pos,
      fun x hx => by rw [show x=0 by omega];exact rat_clear (hf 0).1⟩
  | succ n ih =>
    obtain ⟨a,g,ha,hg⟩ := ih
    let d := (f (n+1)).den
    refine ⟨a*d,fun x => if x ≤ n then g x*d else a*(f (n+1)).num.toNat,
      Nat.mul_pos ha (f (n+1)).den_pos,fun x hx => ?_⟩
    dsimp only
    split
    next h =>
      rw [Rat.natCast_mul,Rat.natCast_mul,hg x h]
      grind
    next =>
      rw [show x=n+1 by omega,Rat.natCast_mul,Rat.natCast_mul,rat_clear (hf _).1]
      unfold d
      grind

theorem expectation {n : Nat} {p : Params} (hp : r p n % 2 = p.s)
    {f : Nat → Rat} (hf : UnitTest f) :
    (law n (m p)).E f = finiteMean p n (actual p n f) := by
  obtain ⟨a,g,ha,hg⟩ := clear hf (r p n)
  have h := FlagBox.normalized hp ha hg
  rw [← h,Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev]
  have e : (law n (m p)).E (fun x => (g x:Rat)) =
      (law n (m p)).E (fun x => f x*(a:Rat)) := by
    unfold Law.E
    apply sum_eq
    intro i hi
    have hu := ((unsigned_list _).2 i).mp hi
    change i ≤ m p+n at hu
    dsimp only
    rw [hg i (by unfold r;omega),Rat.mul_comm (a:Rat)]
  rw [ActualLaw.expect,Law.E_mul,Rat.div_def] at e
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr ha))
  have hh := congrArg (fun y : Rat => y * (a:Rat)⁻¹) e
  rw [Rat.mul_assoc _ (a:Rat),he,Rat.mul_one] at hh
  rw [← hh];unfold r;grind


def parameters (s m : Nat) : Params :=
  ⟨s%2,m%2,m/2,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1)),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 1))⟩

theorem mult (s b : Nat) : m (parameters s b) = b := by unfold m parameters;dsimp;omega

theorem sign {s : Nat} (hs : s ≤ 1) (b : Nat) : (parameters s b).s = s := by
  change s%2=s;omega

theorem parity (n b : Nat) :
    r (parameters ((n+b)%2) b) n %2 = (parameters ((n+b)%2) b).s := by
  rw [r,mult,sign (by omega)]

def event (s m : Nat) (f : Nat → Rat) :=
  limitCut (parameters s m) (trial (parameters s m) f)

def error (n : Nat) : Rat := 14872398004224*q (n/2)

theorem tv {n : Nat} (hn : 2 ≤ n) (b : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Within (event ((n+b)%2) b f) ((law n b).E f) (error n) := by
  have hp := parity n b
  have h := uniform_tv hn (actual_test _ _ hf) (trial_unit hf _) (actual_coupled hp hf)
  rw [← expectation hp hf,mult,geometric_rate] at h
  exact h

theorem decay {K ε : Rat} (hK : 0 ≤ K) (he : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → K*q (n/2) < ε := by
  have hp : 0 < K+1 := by grind
  obtain ⟨N,hN⟩ := q_small (ε/(K+1)) ((Rat.lt_div_iff hp).mpr (by grind))
  refine ⟨2*N,fun n hn => ?_⟩
  have hh := (Rat.lt_div_iff hp).mp (hN (n/2) (by omega))
  have := q_nn (n/2)
  have := Rat.mul_nonneg hK (q_nn (n/2))
  grind

theorem error_decay {ε : Rat} (he : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → error n < ε := decay (by decide +kernel) he

theorem same_cut {v : Nat → Rat} {c : Rat → Prop}
    (op : ∀ y, c y → ∃ z, y < z ∧ c z)
    (h : ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → Within c (v n) ε) :
    Regular v ∧ cut v = c := by
  have close {a b e : Rat} (h : Within c a e) (g : Within c b e) : a ≤ b+2*e := by
    by_cases hm : a ≤ b+2*e
    · exact hm
    have := h.2 (b+e) (by grind)
    have := g.1 _ this
    grind
  have reg : Regular v := by
    intro ε he
    obtain ⟨N,hN⟩ := h (ε/2) (by grind)
    exact ⟨N,fun i j hi hj => ⟨by have := close (hN i hi) (hN j hj);grind,
      by have := close (hN j hj) (hN i hi);grind⟩⟩
  refine ⟨reg,funext fun y => propext ⟨?_,?_⟩⟩
  · rintro ⟨ε,he,N,hN⟩
    obtain ⟨M,hM⟩ := h ε he
    exact (hM (N+M) (by omega)).2 y (by have := hN (N+M) (by omega);grind)
  · intro hy
    obtain ⟨z,hz,hc⟩ := op _ hy
    obtain ⟨N,hN⟩ := h ((z-y)/2) (by grind)
    refine ⟨(z-y)/2,by grind,N,fun i hi => ?_⟩
    have := (hN i hi).1 _ hc
    grind

theorem open_limit (p : Params) (f : Kernel) (y : Rat) (hy : limitCut p f y) :
    ∃ z, y < z ∧ limitCut p f z := by
  obtain ⟨L,b,hb,hu,h⟩ := hy
  have hz := (Rat.lt_div_iff hb).mpr h
  let z := box L (weightTest p.mass f)/b
  have he : y < z := hz
  exact ⟨(y+z)/2,by grind,L,b,hb,hu,(Rat.lt_div_iff hb).mp (by change (y+z)/2 < z;grind)⟩

theorem wider {c : Rat → Prop} {a e u : Rat} (h : Within c a e) (he : e ≤ u) :
    Within c a u :=
  ⟨fun y hy => by have := h.1 _ hy;grind,fun y hy => h.2 _ (by grind)⟩

theorem distribution {R : Nat → Nat} {s m : Nat}
    (hs : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R)
    {f : Nat → Rat} (hf : UnitTest f) :
    Regular (fun i => (law (R i) m).E f) ∧ cut (fun i => (law (R i) m).E f) = event s m f := by
  apply same_cut (open_limit _ _)
  intro ε he
  obtain ⟨L,hL⟩ := error_decay he
  obtain ⟨N,hN⟩ := hd (L+2)
  refine ⟨N,fun i hi => ?_⟩
  have hi' := hN i hi
  have h := tv (by omega : 2 ≤ R i) m hf
  rw [hs i] at h
  exact wider h (Rat.le_of_lt (hL _ (by omega)))

def ranks (s m i : Nat) := 2*i+2+(s+m)%2

theorem ranks_parity {s : Nat} (hs : s ≤ 1) (m i : Nat) :
    (ranks s m i+m)%2=s := by unfold ranks;omega

theorem ranks_diverge (s m : Nat) : MomentDom.Diverges (ranks s m) :=
  fun L => ⟨L,fun i hi => by unfold ranks;omega⟩

theorem odd_laws (d : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    event 0 (2*d+1) f = event 1 (2*d+1) f := by
  have hs := ranks_parity (by decide : 0 ≤ 1) (2*d+1)
  have ht := ranks_parity (by decide : 1 ≤ 1) (2*d+1)
  have hx := distribution hs (ranks_diverge _ _) hf
  have hy := distribution ht (ranks_diverge _ _) hf
  rw [← hx.2,← hy.2]
  exact TestLimit.odd_cut (FlagPairs.samples_free hs (ranks_diverge _ _))
    (FlagPairs.samples_free ht (ranks_diverge _ _)) hf

open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.Cover
open scoped Classical
noncomputable section

def indicator (E : Nat → Prop) (x : Nat) := if E x then (1:Nat) else 0

def test (E : Nat → Prop) (x : Nat) := (indicator E x:Rat)

theorem is_test (E : Nat → Prop) : UnitTest (test E) := by
  intro x;unfold test indicator;split <;> decide +kernel

theorem external_tv {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat}
    (p : Projection z B) (h : OfType B n m) (D : Domain B) (hn : 2 ≤ n) (E : Nat → Prop) :
    Within (event ((n+m)%2) m (test E))
    (((presentation D).outside p (fun H => (presentation D).outside p (fun K =>
      indicator E (codim (freeDomain (n+m)) (liftedBase p h H) (liftedBase p h K)))):Rat) /
    (((Presentation.E (model D))^2 : Nat) : Rat)) (error n) := by
  rw [← ActualLaw.external_test p h D]
  exact tv hn m (is_test _)

theorem quotient_tv {A B : Type} [IntModule A] [IntModule B] {z : A} {n m : Nat}
    (p : Projection z B) (h : OfType B n m) (D : Domain B) (hn : 2 ≤ n) (E : Nat → Prop) :
    Within (event ((n+m)%2) m (test E))
    (((points D).sum (fun s => (points D).sum (fun t =>
      (spaces D s).card * (spaces D t).card * indicator E (defect D s t))) : Rat) /
      (((Presentation.E (model D))^2 : Nat) : Rat)) (error n) := by
  rw [← ActualLaw.quotient_test p h D]
  exact tv hn m (is_test _)
end


theorem full_probability {s : Nat} (hs : s ≤ 1) (m : Nat) :
    event s m (fun _ => 1) = fun y => y < 1 := by
  have h : UnitTest (fun _ => 1) := fun _ => by dsimp only;decide +kernel
  have he (i : Nat) : (law i m).E (fun _ => 1) = 1 := by
    unfold Law.E
    simp only [Rat.mul_one]
    exact normalized i m
  rw [← (distribution (ranks_parity hs m) (ranks_diverge _ _) h).2]
  simp only [he]
  funext y
  apply propext
  constructor
  · rintro ⟨ε,he,N,hN⟩
    have := hN N (Nat.le_refl _)
    grind
  · intro hy
    exact ⟨(1-y)/2,by grind,0,fun _ _ => by grind⟩

/-- Every bounded test has the same limit as its sum against the first
i+1 point masses. Along each row the probabilities converge coordinate by
coordinate. Uniform tightness controls all remaining coordinates. -/
theorem probability_sum {s : Nat} (hs : s ≤ 1) (m : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    let μ := fun i => law (ranks s m i) m
    (∀ k, Regular (fun i => (μ i).prob k) ∧
      cut (fun i => (μ i).prob k) = event s m (point · k)) ∧
    Regular (fun i => TestLimit.part (μ i) i f) ∧
      cut (fun i => TestLimit.part (μ i) i f) = event s m f := by
  intro μ
  have h := distribution (ranks_parity hs m) (ranks_diverge _ _) hf
  have hp := FlagPairs.samples_free (ranks_parity hs m) (ranks_diverge _ _)
  have hh : Together (fun i => TestLimit.part (μ i) i f) (fun i => (μ i).E f) := by
    intro ε he
    obtain ⟨L,hL⟩ := TestLimit.truncate (MomentTail.growth hp.counted) ε he
    exact ⟨L,fun i hi => (hL i hi i f hf).symm⟩
  refine ⟨fun k => ?_,MomentLimit.transport hh h.1,hh.cut_eq.trans h.2⟩
  apply distribution (ranks_parity hs m) (ranks_diverge _ _)
  intro j; dsimp only;unfold point;split <;> decide +kernel


end Dicyclic.ActualTests

end
section -- Rectangular

/-!
The rectangular hit limit via first-column recurrences. The finite
complement identity and the analogous identity for the truncated
intersection sums control both signs of the dimension excess. No rank
enumeration or interchange of formal series is needed.
-/
namespace Dicyclic.Rectangular
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation

def U (r c : Nat) := q r + (1-q r)*probability r c

theorem uniform_base (c : Nat) : U 0 c = 1 := by unfold U; rw [q_zero]; grind

theorem uniform_step (r c : Nat) :
    U (r+1) (c+1) = q (r+1)*U (r+1) c + (1-q (r+1))*U r c := by
  unfold U
  rw [probability,q_step]
  grind

theorem complement (r c : Nat) :
    q r * (1 - probability (r+1) c) = q c * U r c := by
  induction c generalizing r with
  | zero =>
    unfold U
    rw [q_zero,probability]
    cases r <;> rw [probability] <;> grind
  | succ c ih =>
    cases r with
    | zero =>
      have h := ih 0
      rw [uniform_base,q_zero] at h
      rw [uniform_base, probability,q_step c, q_step 0,q_zero]
      grind
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      rw [uniform_step,probability, q_step (r+1),q_step c]
      rw [q_step r] at h' ⊢
      grind

theorem U_close (r c : Nat) : Close (U r c) (probability r c) (q r) := by
  have h := probability_unit r c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  unfold Close U
  grind

def W (d L : Nat) := sum (unsigned L) (fun t => piTerm d t * q t)
def posD (d L : Nat) := P L * W d L
def negD (d L : Nat) := q d * posD d L
def target (x : Int) (L : Nat) :=
  q (-x).toNat * posD x.natAbs L

theorem W_nonneg (d L : Nat) : 0 ≤ W d L :=
  sum_nonneg _ fun _ _ => Rat.mul_nonneg (pi_nn _ _) (q_nn _)

theorem W_bound (d L : Nat) : W d L ≤ piSum d L := by
  apply sum_mono; intro t _
  have h := Rat.mul_le_mul_of_nonneg_left (q_one t) (pi_nn d t)
  rw [Rat.mul_one] at h
  exact h

theorem posD_bounds (d L : Nat) : 0 ≤ posD d L ∧ posD d L ≤ 1+32*q L :=
  ⟨Rat.mul_nonneg (P_unit L).1 (W_nonneg _ _),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (W_bound d L) (P_unit L).1) (pi_normalized d L).1⟩

theorem lower_shift (d t : Nat) :
    piTerm d (t+1) * (1-q (t+1)) = q (d+1) * (piTerm (d+1) t * q t) := by
  have h : (t+1)*(t+1+d) = (d+1)+(t*(t+(d+1))+t) := by
    rw [Nat.succ_mul,show t+1+d=t+(d+1) by omega]; omega
  unfold piTerm
  rw [h,q_add,q_add _ t,show t+1+d=t+(d+1) by omega]
  have := inv_step t
  grind

theorem complement_sum (d L : Nat) :
    piSum d (L+1) = W d (L+1) + q (d+1) * W (d+1) L := by
  have h (j n : Nat) : W j (n+1) = piTerm j (n+1)*q (n+1)+ W j n := by
    unfold W; rw [unsigned,sum]
  have h' (j n : Nat) : piSum j (n+1) = piTerm j (n+1)+piSum j n := by
    unfold piSum; rw [unsigned,sum]
  induction L with
  | zero =>
    rw [h',h]
    have hx := lower_shift d 0
    simp only [W,piSum,unsigned,sum,Rat.add_zero, q_zero, Rat.mul_one] at *
    grind
  | succ L ih =>
    rw [h',h,h (d+1)]
    have := lower_shift d (L+1)
    grind

theorem posD_close (d L : Nat) :
    Close (posD d L + q (d+1) * posD (d+1) L) 1 (48*q L) := by
  have hx := complement_sum d L
  rw [show piSum d (L+1) = piTerm d (L+1) + piSum d L by unfold piSum; rw [unsigned,sum],
      show W d (L+1) = piTerm d (L+1)*q (L+1)+W d L by unfold W; rw [unsigned,sum]] at hx
  have hm := pi_normalized d L
  have h1 := pi_le d (L+1)
  have h2 := q_mono (show L ≤ (L+1)*(L+1+d) by rw [Nat.succ_mul]; omega)
  have h3 := Rat.mul_nonneg (P_unit L).1 (pi_nn d (L+1))
  have h4 := Rat.mul_le_mul_of_nonneg_right (P_unit L).2 (pi_nn d (L+1))
  have h5 := Rat.mul_nonneg h3 (q_nn (L+1))
  have h6 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) h3
  have h7 := q_nn L
  unfold Close at hm ⊢
  unfold posD
  have he := congrArg (fun x : Rat => P L * x) hx
  grind


theorem prob_step_pos (r c d : Nat) (hc : c = r+d) :
    probability (r+1) c = 1 - q d * U r c := by
  have h := complement r c
  rw [show q c = q r * q d by rw [hc,q_add]] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (q_pos r) <;> grind

theorem prob_step_neg (r c d : Nat) (hr : r = c+d) :
    U r c = q d * (1 - probability (r+1) c) := by
  have h := complement r c
  rw [show q r = q c * q d by rw [hr,q_add]] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (q_pos c) <;> grind

private theorem next_pos {r c d L : Nat} (hc : c = r+(d+1))
    (h : Close (probability r c) (posD (d+1) L) (96*q L + 2*q r)) :
    Close (probability (r+1) c) (posD d L) (48*q L + q (d+1)*(96*q L + 3*q r)) := by
  have h0 := posD_close d L
  have h1 := ((U_close r c).trans h).scale (q_nn (d+1))
  rw [prob_step_pos r c _ hc]
  unfold Close at *
  grind

theorem pos_side (r c d L : Nat) (hc : c = r+d) (hd : 1 ≤ d) :
    Close (probability r c) (posD d L) (96*q L + 2*q r) := by
  induction r generalizing d with
  | zero =>
    have h := posD_bounds d L
    have := q_nn L
    rw [probability,q_zero]
    unfold Close
    grind
  | succ r ih =>
    have hc' : c = r+(d+1) := by omega
    have h0 := next_pos hc' (ih _ hc' (by omega))
    apply h0.enlarge
    have h1 := q_mono (show 2 ≤ d+1 by omega)
    rw [show q 2 = 1/4 by decide +kernel] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (q_nn r)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (q_nn L)
    have := q_nn r
    have := q_nn L
    rw [q_step r]
    grind

theorem pos_bound (r c d L : Nat) (hc : c = r+d) :
    Close (probability r c) (posD d L) (96*q L + 4*q r) := by
  cases r with
  | zero =>
    have := posD_bounds d L
    have := q_nn L
    rw [probability,q_zero]
    unfold Close
    grind
  | succ r =>
    have hc' : c = r+(d+1) := by omega
    apply (next_pos hc' (pos_side _ _ _ L hc' (by omega))).enlarge
    have h := q_mono (show 1 ≤ d+1 by omega)
    rw [show q 1 = 1/2 by decide +kernel] at h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (q_nn r)
    have h2 := Rat.mul_le_mul_of_nonneg_right h (q_nn L)
    have := q_nn r
    rw [q_step r]
    grind

theorem neg_aux (r c d L j : Nat) (hr : r = c+d) (hd : 1 ≤ d) :
    Close (probability r c) (negD d L) (48*q L + 2*q r + 33*q j) := by
  induction j generalizing r d with
  | zero =>
    have h := posD_bounds d L
    have h1 := Rat.mul_nonneg (q_nn d) h.1
    have h2 := Rat.mul_le_mul_of_nonneg_right (q_one d) h.1
    have := probability_unit r c
    have := q_nn L
    have := q_nn r
    rw [q_zero]
    unfold Close negD
    grind
  | succ j ih =>
    have hx := ih (r+1) (d+1) (by omega) (by omega)
    have hp := posD_close d L
    have hc : Close (1-probability (r+1) c) (posD d L)
        (96*q L + 2*q (r+1) + 33*q j) := by
      unfold negD at hx
      unfold Close at *
      grind
    have h1 := U_close r c
    rw [prob_step_neg _ _ _ hr] at h1
    apply (h1.symm.trans (hc.scale (q_nn d))).enlarge
    have h := q_mono hd
    rw [show q 1 = 1/2 by decide +kernel] at h
    have h2 := Rat.mul_le_mul_of_nonneg_right h (q_nn L)
    have h3 := Rat.mul_le_mul_of_nonneg_right h (q_nn r)
    have h4 := Rat.mul_le_mul_of_nonneg_right h (q_nn j)
    have := q_nn r
    rw [q_step j,q_step r]
    grind

theorem rectangular (r c L : Nat) :
    Close (probability r c) (target ((c : Int)-r) L) (96*q L + 4*q r) := by
  unfold target
  by_cases h : r ≤ c
  · rw [show (-((c:Int)-r)).toNat = 0 by omega, q_zero,Rat.one_mul]
    exact pos_bound _ _ _ _ (by omega)
  · have heq : ((c:Int)-r).natAbs = (-((c:Int)-r)).toNat := by omega
    rw [heq]
    apply (neg_aux r c _ L L (by omega) (by omega)).enlarge
    have := q_nn L
    have := q_nn r
    grind


theorem target_formula (x : Int) (L : Nat) :
    target x L = P L * sum (unsigned L) (fun t => piTerm x.natAbs t * q (t + (-x).toNat)) := by
  simp only [target, posD, W, q_add _ (-x).toNat, ← Rat.mul_assoc, sum_right]
  grind

theorem target_bounds (x : Int) (L : Nat) :
    0 ≤ target x L ∧ target x L ≤ 1 + 32*q L := by
  have h := posD_bounds x.natAbs L
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_one (-x).toNat) h.1
  rw [Rat.one_mul] at h2
  exact ⟨Rat.mul_nonneg (q_nn _) h.1, Rat.le_trans h2 h.2⟩

theorem rectangular_sharp (r c L : Nat) :
    Close (probability r c) (target ((c : Int)-r) L) (2*q r + 100*q L) := by
  have h := rectangular (r+L) (c+L) L
  rw [show ((c+L : Nat) : Int) - ((r+L : Nat) : Int) = (c:Int)-r by omega] at h
  have h1 := diagonal r c L
  have h2 := q_mono (show L ≤ r+L by omega)
  have h3 := q_nn (r+L)
  unfold Close at *
  grind

/-- The finite D-truncations approach the rectangular hit probability
with error at most 2·2^{-r} in the limit. -/
theorem rectangular_limit (r c : Nat) (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (probability r c) (target ((c:Int)-r) L) (2*q r + ε) := by
  obtain ⟨N,hN⟩ := q_small (ε / 4) ((Rat.lt_div_iff (by decide +kernel)).mpr (by grind))
  refine ⟨N, fun L hL => (rectangular_sharp r c L).enlarge ?_⟩
  have h := hN L hL
  have := q_nn L
  grind

theorem transfer_prob (r c a b : Nat) (h : c+b = a+r) :
    Close (probability r c) (probability b a) (2*q r + 2*q b) := by
  by_cases h' : r ≤ b
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h'
    have hg := diagonal r c t
    have h1 := q_nn b
    have heq : a = c+t := by omega
    rw [← ht, ← heq] at hg
    unfold Close; grind
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show b ≤ r by omega)
    have hg := diagonal b a t
    have h1 := q_nn r
    have heq : c = a+t := by omega
    rw [← ht, ← heq] at hg
    unfold Close; grind

end Dicyclic.Rectangular

end
section -- Growth

/-!
Two independent growing multiplicities (§6.3).

All estimates concern the actual finite rational sums. The constants are
represented by regular rational sequences, with equality defined by Same.
The two coordinates of the product use the parity of n and of n+m. The
shift-2 endpoint is transported back to parity zero. Rate allows every
nonnegative constant in the internal-pair error.

The only group-specific input to the analytic conclusion is a conditional
event bound and the internal-pair estimate. The finite separation input
is exactly the domain of Dicyclic.Mixed.verified.
-/

namespace Dicyclic.Growth

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Rectangular

/-- A parity digit or the redundant shift 2 (translation of digit 0). -/
def atom (s : Nat) (i : Int) := gauss (1-(s:Int)) i
def x (s : Nat) (i u : Int) := i+u-s
def integrand (y : Int) (t : Nat) (top : Bool) :=
  piTerm y.natAbs t * (if top then 1-q (t+(-y).toNat) else 1)

def inner (y : Int) (L : Nat) (top : Bool) :=
  sum (unsigned L) fun t => integrand y t top

def part (s L : Nat) (top : Bool) :=
  sum (signed L) fun i => sum (signed L) fun u =>
    atom s i * (atom s u * inner (x s i u) L top)

def center (s L : Nat) := part s L true / part s L false

theorem atom_nn (s : Nat) (i : Int) : 0 ≤ atom s i := q_nn _

theorem int_unit (y : Int) (t : Nat) (top : Bool) :
    0 ≤ integrand y t top ∧ integrand y t top ≤ piTerm y.natAbs t := by
  unfold integrand
  cases top with
  | false => simp only [Bool.false_eq_true,↓reduceIte,Rat.mul_one]; exact ⟨pi_nn _ _,Rat.le_refl⟩
  | true =>
    simp only [↓reduceIte]
    have h := pi_nn y.natAbs t
    have h1 := Rat.mul_le_mul_of_nonneg_left (q_one (t+(-y).toNat)) h
    have h2 := Rat.mul_nonneg h (q_nn (t+(-y).toNat))
    grind

theorem inner_nn (y : Int) (L : Nat) (top : Bool) : 0 ≤ inner y L top :=
  sum_nonneg _ fun t _ => (int_unit y t top).1

theorem inner_den (y : Int) (L : Nat) : inner y L false = piSum y.natAbs L := by
  simp only [inner,integrand,piSum,Bool.false_eq_true,↓reduceIte,Rat.mul_one]

theorem inner_num (y : Int) (L : Nat) :
    P L * inner y L true = P L * piSum y.natAbs L - target y L := by
  rw [target_formula]
  have h (t : Nat) : integrand y t true =
      piTerm y.natAbs t - piTerm y.natAbs t * q (t+(-y).toNat) := by
    simp only [integrand,↓reduceIte];grind
  simp only [inner,h,sum_sub,piSum]
  grind

theorem inner_upper (y : Int) (L : Nat) : inner y L true ≤ inner y L false := by
  rw [inner_den]
  exact sum_mono _ fun t _ => (int_unit y t true).2

theorem part_nn (s L : Nat) (top : Bool) : 0 ≤ part s L top :=
  sum_nonneg _ fun _ _ => sum_nonneg _ fun _ _ =>
    Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))

theorem part_upper (s L : Nat) : part s L true ≤ part s L false :=
  sum_mono _ fun _ _ => sum_mono _ fun _ _ =>
    Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
      (inner_upper _ _) (atom_nn ..)) (atom_nn ..)

theorem part_mono (s : Nat) (top : Bool) {L J : Nat} (h : L ≤ J) :
    part s L top ≤ part s J top := by
  have hn (i u : Int) : 0 ≤ atom s i * (atom s u * inner (x s i u) L top) :=
    Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))
  unfold part
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun u _ => hn i u)
  apply sum_mono;intro i _
  apply Rat.le_trans (signed_mono h (hn i))
  apply sum_mono;intro u _
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  exact unsigned_mono h fun t => (int_unit _ t top).1

theorem part_ge (s L : Nat) : 1 ≤ part s L false := by
  apply Rat.le_trans _ (part_mono s false (Nat.zero_le L))
  have h : atom s 0 = 1 := by simp only [atom,gauss,Int.zero_mul,Int.toNat_zero,q_zero]
  simp only [part,signed,sum,Rat.add_zero,h,Rat.one_mul,inner_den,piSum,unsigned,pi_zero]
  exact recip_ge _

theorem part_pos (s L : Nat) : 0 < part s L false := by have := part_ge s L; grind

theorem center_unit (s L : Nat) : 0 ≤ center s L ∧ center s L ≤ 1 := by
  have hp := part_pos s L
  have h := part_nn s L true
  have h' := part_upper s L
  unfold center
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

theorem center_mul (s L : Nat) : center s L * part s L false = part s L true :=
  Rat.div_mul_cancel (Rat.ne_of_gt (part_pos s L))


def upar (p : Params) := p.s + p.e

def base (p : Params) : Kernel := fun i j u v t =>
  atom p.s i * (atom p.s u * (atom (upar p) j *
    (atom (upar p) v * piTerm (x (upar p) j v).natAbs t)))

def reference (p : Params) (L : Nat) (top : Bool) : Kernel := fun i j u v t =>
  base p i j u v t * (P L * inner (x p.s i u) L top *
    (if top then 1-q (p.k j v t) else 1))

def actual (p : Params) (top : Bool) : Kernel := fun i j u v t =>
  p.mass i j u v t * (if top then 1-p.F i j u v t else 1)

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    sum xs (fun i => sum ys (fun j => f i j)) =
    sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [sum]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sum, Rat.zero_add];exact ih
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem x_upper (p : Params) (j v : Int) : x (upar p) j v = j+v-p.s-p.e := by
  unfold x upar; omega

theorem base_nn (p : Params) (i j u v : Int) (t : Nat) : 0 ≤ base p i j u v t := by
  unfold base
  exact Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (pi_nn ..))))

theorem base_dom (p : Params) (i j u v : Int) (t : Nat) :
    base p i j u v t ≤ major p.A p.C i j u v t := by
  have hg (s : Nat) (a : Int) := atom_nn s a
  have h := pi_le (x (upar p) j v).natAbs t
  have hq := q_mono (Nat.mul_le_mul_left t (Nat.le_add_right t (x (upar p) j v).natAbs))
  have hs := q_nn (t*t)
  have hb : piTerm (x (upar p) j v).natAbs t ≤ 256 * square t := by
    unfold square;grind
  have hx := Rat.mul_le_mul_of_nonneg_left hb
    (Rat.mul_nonneg (hg p.s i) (Rat.mul_nonneg (hg (upar p) j)
      (Rat.mul_nonneg (hg p.s u) (hg (upar p) v))))
  have he : atom (upar p) = gauss p.C := by
    unfold atom Params.C upar
    rw [show (1-(↑(p.s+p.e):Int)) = (1-(p.s:Int)-p.e) by omega]
  have ha : atom p.s = gauss p.A := rfl
  unfold base major
  rw [he,ha] at hx ⊢
  grind

private theorem ref_one (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    reference p L top i j u v t =
    P L * ((atom p.s i * (atom p.s u * inner (x p.s i u) L top)) *
      (atom (upar p) j * (atom (upar p) v * integrand (x (upar p) j v) t top))) := by
  have h : p.k j v t = t + (-(x (upar p) j v)).toNat := by unfold Params.k; rw [x_upper]; omega
  unfold reference base integrand
  rw [h]
  grind

theorem reference_product (p : Params) (L : Nat) (top : Bool) :
    box L (reference p L top) = P L * (part p.s L top * part (upar p) L top) := by
  let f (i u : Int) := atom p.s i * (atom p.s u * inner (x p.s i u) L top)
  let g (j v : Int) := atom (upar p) j * (atom (upar p) v * inner (x (upar p) j v) L top)
  have he (i j u v : Int) :
      (sum (unsigned L) fun t => reference p L top i j u v t) = P L * (f i u * g j v) := by
    simp only [ref_one,sum_left,f,g,inner]
  unfold box
  simp only [he]
  calc
    _ = (sum (signed L) fun i => sum (signed L) fun u => sum (signed L) fun j =>
      sum (signed L) fun v => P L * (f i u * g j v)) := by
      exact congrArg (sum (signed L)) (funext fun i => sum_swap _ _ _)
    _ = _ := by
      simp only [sum_left,sum_right]
      rfl


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem base_tilted (p : Params) (i j u v : Int) (t : Nat) :
    base p i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (base_dom p i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind



def err (p : Params) (L t : Nat) := z (2*p.d) t + q L

def joint (p : Params) (L : Nat) (i j u v : Int) :=
  if p.ok i j ∧ p.ok u v then ratio L (p.gap i j) * ratio L (p.gap u v) else 0

theorem err_nn (p : Params) (L t : Nat) : 0 ≤ err p L t :=
  Rat.add_nonneg (Rat.le_of_lt (z_pos ..)) (q_nn _)

theorem joint_est (p : Params) (L : Nat) (i j u v : Int) (t : Nat) :
    Close (joint p L i j u v) 1 (20*err p L (D i j u v t)) := by
  let e := err p L (D i j u v t)
  have h1 : z (2*p.d) (D i j u v t) ≤ e := by unfold e err; have := q_nn L; grind
  have h2 : q L ≤ e := by unfold e err; have := z_pos (2*p.d) (D i j u v t); grind
  have hn : 0 ≤ 4*e := Rat.mul_nonneg (by decide +kernel) (err_nn ..)
  unfold joint
  split
  · have h3 : q (p.gap i j) ≤ e := by
      apply Rat.le_trans _ h1
      apply z_bound
      unfold Params.gap D; omega -splitNatAbs
    have h4 : q (p.gap u v) ≤ e := by
      apply Rat.le_trans _ h1
      apply z_bound
      unfold Params.gap D; omega -splitNatAbs
    have h := (ratio_close h2 h3).product (ratio_close h2 h4) (ratio_nn _ _)
      (by decide +kernel) (ratio_le _ _) (by decide +kernel : (1:Rat) ≤ 1) hn hn
    rw [Rat.one_mul] at h
    exact h.enlarge (show 4*(4*e)+1*(4*e) ≤ 20*e by grind)
  next hx =>
    have hh : 1 ≤ e := by
      apply Rat.le_trans _ h1
      rw [← q_zero]
      apply z_bound
      unfold Params.ok at hx
      unfold D; omega -splitNatAbs
    change Close 0 1 (20*e)
    unfold Close; grind

theorem actual_joint (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    (P L*P L)*actual p top i j u v t =
      base p i j u v t * (joint p L i j u v * (if top then 1-p.F i j u v t else 1)) := by
  unfold actual Params.mass joint
  split
  next h =>
    unfold base
    rw [x_upper, pi_coordinate]
    have h1 : atom p.s = gauss p.A := rfl
    have h2 : atom (upar p) = gauss p.C := by
      unfold atom Params.C upar
      rw [show (1-(↑(p.s+p.e):Int)) = (1-(p.s:Int)-p.e) by omega]
    rw [h1,h2]
    unfold Params.bare ratio
    grind
  next => rw [Rat.zero_mul,Rat.mul_zero,Rat.mul_zero]

theorem actual_close (p : Params) (L : Nat) (i j u v : Int) (t : Nat)
    (hi : p.ok i j) (hu : p.ok u v) :
    Close (1-p.F i j u v t)
      (P L * inner (x p.s i u) L true * (1-q (p.k j v t)))
      (132 * err p L (D i j u v t)) := by
  have hx : (p.cols j v t : Int) - p.rows i j u v t = x p.s i u := by
    unfold Params.rows Params.cols Params.h Params.k Params.gap x
    unfold Params.ok at hi hu
    omega
  have hr : q (p.rows i j u v t) ≤ z (2*p.d) (D i j u v t) := by
    apply z_bound
    unfold Params.rows Params.gap D
    omega -splitNatAbs
  have hp := rectangular_sharp (p.rows i j u v t) (p.cols j v t) L
  rw [hx] at hp
  have hπ := pi_normalized (x p.s i u).natAbs L
  have hδ := z_pos (2*p.d) (D i j u v t)
  have hk : 0 ≤ 1-q (p.k j v t) := by have := q_one (p.k j v t); grind
  have hq := q_nn L
  have he : Close (1-probability (p.rows i j u v t) (p.cols j v t))
      (P L * inner (x p.s i u) L true) (132 * err p L (D i j u v t)) := by
    rw [inner_num]
    unfold Close at *
    unfold err
    grind
  have hi' := he.scale hk
  have he' := Rat.mul_nonneg (q_nn (p.k j v t)) (err_nn p L (D i j u v t))
  unfold Close at *
  unfold Params.F factor
  grind


theorem ref_unit (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    0 ≤ P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ∧
    P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ≤ 33 := by
  have h := Rat.mul_nonneg (P_unit L).1 (inner_nn (x p.s i u) L top)
  have hu : inner (x p.s i u) L top ≤ piSum (x p.s i u).natAbs L :=
    sum_mono _ fun _ _ => (int_unit ..).2
  have hb := Rat.mul_le_mul_of_nonneg_left hu (P_unit L).1
  have hp := (pi_normalized (x p.s i u).natAbs L).1
  have hq := q_one L
  have h1 := Rat.mul_nonneg h (q_nn (p.k j v t))
  have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (p.k j v t)) h
  split <;> grind

theorem discrepancy (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    let a := if top then 1-p.F i j u v t else 1
    let b := P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1)
    Close (joint p L i j u v * a) b (152 * err p L (D i j u v t)) := by
  let e := err p L (D i j u v t)
  have he : 0 ≤ e := err_nn ..
  have hw := joint_est p L i j u v t
  have ht := q_nn L
  have hz := z_pos (2*p.d) (D i j u v t)
  by_cases h : p.ok i j ∧ p.ok u v
  · cases top
    · simp only [Bool.false_eq_true,↓reduceIte,Rat.mul_one,inner_den]
      have hp := pi_normalized (x p.s i u).natAbs L
      apply (hw.trans hp.symm).enlarge
      unfold err; grind
    · simp only [↓reduceIte]
      have h1 : 0 ≤ p.F i j u v t ∧ p.F i j u v t ≤ 1 := factor_unit ..
      have h2 := actual_close p L i j u v t h.1 h.2
      have hh := hw.product h2 (by grind) (by decide +kernel)
        (show 1 - p.F i j u v t ≤ 1 by grind) (show (1:Rat) ≤ 1 by decide +kernel)
        (show 0 ≤ 20*e by grind) (show 0 ≤ 132*e by grind)
      rw [Rat.one_mul,Rat.one_mul] at hh
      exact hh.enlarge (by grind)
  · have hhi : 1 ≤ e := by
      have h1 : 1 ≤ z (2*p.d) (D i j u v t) := by
        rw [← q_zero];apply z_bound
        unfold Params.ok at h
        unfold D;omega -splitNatAbs
      unfold e err; grind
    dsimp only
    rw [joint,ite_eq_right h,Rat.zero_mul]
    have hb := ref_unit p L top i j u v t
    unfold Close
    unfold e at hhi
    grind

def localError (p : Params) (L : Nat) := 134217728 * 152 * (q p.d + q L)
def boxError (p : Params) (L : Nat) := localError p L * 162

theorem point_est (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    Close ((P L * P L) * actual p top i j u v t) (reference p L top i j u v t)
      (localError p L * geometric i j u v t) := by
  rw [actual_joint,reference]
  apply ((discrepancy p L top i j u v t).scale (base_nn p i j u v t)).enlarge
  have hh := Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 152) (err_nn p L (D i j u v t))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (base_tilted p i j u v t) hh)
  have h0 := geom_nn i j u v t
  have h1 := Rat.mul_le_mul_of_nonneg_right (q_one (D i j u v t)) (Rat.mul_nonneg (q_nn L) h0)
  have hz : q (D i j u v t) * z (2*p.d) (D i j u v t) = q p.d := by
    unfold z
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _)), show 2*p.d/2=p.d by omega]
  unfold localError err
  have hh2 := congrArg (fun a => a * geometric i j u v t) hz
  grind

theorem boxes (p : Params) (L : Nat) (top : Bool) :
    Close ((P L * P L) * box L (actual p top))
      (P L * (part p.s L top * part (upar p) L top)) (boxError p L) := by
  have h := sum_close L (g := fun i j u v t => P L*P L*actual p top i j u v t)
    (e := fun i j u v t => localError p L * geometric i j u v t) (point_est p L top)
  rw [box_left,box_left,reference_product] at h
  have he : 0 ≤ localError p L := Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg (q_nn _) (q_nn _))
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) he)


def approx (p : Params) (L : Nat) := center p.s L * center (upar p) L

theorem approx_unit (p : Params) (L : Nat) : 0 ≤ approx p L ∧ approx p L ≤ 1 := by
  have h := center_unit p.s L
  have g := center_unit (upar p) L
  have h' := prod_le h.1 g.1 h.2 g.2
  rw [Rat.one_mul] at h'
  exact ⟨Rat.mul_nonneg h.1 g.1,h'⟩

private theorem stable {a b c d e x f : Rat} (hu : 0 ≤ x ∧ x ≤ 1)
    (hf : 1/16 ≤ f) (ha : Close (f*a) c e) (hb : Close (f*b) d e) (hx : x*d = c) :
    Close a (x*b) (32*e) := by
  have he : 0 ≤ e := by unfold Close at ha; grind
  have ht := (hb.scale hu.1).enlarge (Rat.mul_le_mul_of_nonneg_right hu.2 he)
  rw [hx,Rat.one_mul] at ht
  have hm := Rat.mul_le_mul_of_nonneg_right hf he
  have hpos : 0 < f := by grind
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hpos <;> grind

theorem failure_box (p : Params) (L : Nat) :
    Close (p.partialSum false L - p.partialSum true L)
      (approx p L * p.partialSum false L) (32*boxError p L) := by
  have h := boxes p L true
  have g := boxes p L false
  have he : actual p true = fun i j u v t => p.kernel false i j u v t - p.kernel true i j u v t := by
    funext i j u v t
    simp only [actual,Params.kernel,Bool.false_eq_true,↓reduceIte]
    grind
  have hf : actual p false = p.kernel false := by
    funext i j u v t
    simp only [actual,Params.kernel,Bool.false_eq_true,↓reduceIte,Rat.mul_one]
  rw [he,box_sub] at h
  rw [hf] at g
  have hz := prod_le (by decide +kernel : (0:Rat) ≤ 1/4) (by decide +kernel) (P_floor L) (P_floor L)
  rw [show (1:Rat)/4*(1/4) = 1/16 by decide +kernel] at hz
  apply stable (approx_unit p L) hz h g
  unfold approx
  rw [← center_mul p.s L,← center_mul (upar p) L]
  grind

theorem failure_transfer {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (approx p L) (2*summed n + 32*boxError p L) := by
  have hf : Test p.F := fun _ _ _ _ _ => factor_unit ..
  have h := large_box hn hg hf hgf hl
  have he : box L p.mass = p.partialSum false L := rfl
  have hx : box L (weightTest p.mass p.F) = p.partialSum true L := rfl
  rw [he,hx] at h
  have h1 := failure_box p L
  have hm : 1 ≤ p.partialSum false L := mass_lower p L
  have h2 := p.denom_pos L
  have h3 : 0 ≤ 2*summed n + 32*boxError p L := by unfold Close at h h1; grind
  have h4 := Rat.mul_le_mul_of_nonneg_right hm h3
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_left _ h2 <;> grind

theorem joint_rate {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (approx p L)
      (300000000000000 * (q (n/2)+q p.d)) := by
  apply (failure_transfer hn hg hgf hl).enlarge
  rw [geometric_rate]
  have h := q_mono (show p.d ≤ L by unfold r m at hl; omega)
  have := q_nn (n/2)
  have := q_nn p.d
  unfold boxError localError
  grind


private theorem sum_zero (xs : List α) : sum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,ih,Rat.zero_add]

private theorem choose (L : Nat) (a : Rat) :
    sum (signed L) (fun i => if i = 0 then a else 0) = a := by
  induction L with
  | zero => simp only [signed,sum,↓reduceIte,Rat.add_zero]
  | succ L ih =>
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

def embed (s : Nat) (top : Bool) : Kernel := fun i j u v t =>
  if j = 0 then if v = 0 then atom s i * (atom s u * integrand (x s i u) t top)
    else 0 else 0

theorem embed_part (s L : Nat) (top : Bool) : box L (embed s top) = part s L top := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    · rfl
    · exact sum_zero _
  simp only [box,embed,pull,choose,sum_left,part,inner]

theorem embed_dom (s : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    embed s top i j u v t ≤ major (1-(s:Int)) 0 i j u v t := by
  have hz : 0 ≤ major (1-(s:Int)) 0 i j u v t :=
    Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (q_nn _)
      (Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (q_nn _)
        (Rat.mul_nonneg (q_nn _) (q_nn _)))))
  unfold embed
  split
  next hj =>
    split
    next hv =>
      subst j v
      have h := pi_le (x s i u).natAbs t
      have hq := q_mono (Nat.mul_le_mul_left t (Nat.le_add_right t (x s i u).natAbs))
      have hs := q_nn (t*t)
      have hb : integrand (x s i u) t top ≤ 256 * square t := by
        have := (int_unit (x s i u) t top).2
        unfold square; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hb
        (Rat.mul_nonneg (atom_nn s i) (atom_nn s u))
      unfold atom at hm ⊢
      unfold major
      rw [show gauss 0 0 = 1 by decide +kernel]
      grind
    next => exact hz
  next => exact hz

theorem part_tail {s : Nat} (hs : s ≤ 2) (top : Bool) {L J : Nat} (h : L ≤ J) :
    part s J top ≤ part s L top + tail L := by
  rw [←embed_part,←embed_part]
  exact dominated_tail (by omega) (by omega) (by omega) (by omega) h (embed_dom s top)

theorem center_close {s : Nat} (hs : s ≤ 2) {L J : Nat} (h : L ≤ J) :
    Close (center s J) (center s L) (tail L) := by
  have h1 := part_tail hs true h
  have h2 := part_tail hs false h
  have h3 := part_mono s true h
  have h4 := part_mono s false h
  have h5 := center_mul s J
  have h6 := center_mul s L
  have h7 := Rat.mul_le_mul_of_nonneg_left h2 (center_unit s J).1
  have h8 := Rat.mul_le_mul_of_nonneg_left h4 (center_unit s J).1
  have h9 := Rat.mul_le_mul_of_nonneg_right (center_unit s J).2 (Rat.le_of_lt (tail_pos L))
  have h10 := Rat.mul_le_mul_of_nonneg_right (part_ge s L) (Rat.le_of_lt (tail_pos L))
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos s L) <;> grind


theorem translate (L : Nat) (f : Int → Rat) :
    (sum (signed L) fun i => f (i-1)) + f L =
      sum (signed L) f + f (-(L:Int)-1) := by
  induction L with
  | zero =>
    simp only [signed,sum,Rat.add_zero,Int.natCast_zero,Int.neg_zero]
    grind
  | succ L ih =>
    rw [signed,sum,sum,sum,sum]
    simp only [Int.natCast_add,Int.natCast_one]
    rw [show ((L:Int)+1)-1=L by omega,show -((L:Int)+1)=-(L:Int)-1 by omega]
    grind

theorem shift_right (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) :
    (sum (signed L) fun i => f (i-1)) ≤ sum (signed (L+1)) f := by
  have h := translate L f
  rw [signed,sum,sum]
  have := hn L
  have := hn (L+1)
  rw [show -((L:Int)+1)=-(L:Int)-1 by omega]
  grind

theorem shift_left (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ (sum (signed (L+1)) fun i => f (i-1)) := by
  have h := translate L f
  rw [signed,sum,sum]
  have := hn (-(L:Int)-1)
  have := hn (-((L:Int)+1)-1)
  rw [show ((L:Int)+1)-1=L by omega]
  grind

def row (s L : Nat) (top : Bool) (i u : Int) :=
  atom s i * (atom s u * inner (x s i u) L top)

theorem row_nn (s L : Nat) (top : Bool) (i u : Int) : 0 ≤ row s L top i u :=
  Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))

theorem row_mono (s L : Nat) (top : Bool) (i u : Int) :
    row s L top i u ≤ row s (L+1) top i u := by
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  exact unsigned_mono (Nat.le_succ _) fun t => (int_unit _ t top).1

theorem row_translate (L : Nat) (top : Bool) (i u : Int) :
    row 2 L top i u = row 0 L top (i-1) (u-1) := by
  have ha (j : Int) : atom 2 j = atom 0 (j-1) := by
    unfold atom gauss
    rw [show j*(j+(1-(2:Nat)))=(j-1)*((j-1)+(1-(0:Nat))) by grind]
  have hx : x 2 i u = x 0 (i-1) (u-1) := by unfold x;omega
  unfold row
  rw [ha i,ha u,hx]

theorem shift_part (L : Nat) (top : Bool) :
    part 2 L top ≤ part 0 (L+1) top ∧ part 0 L top ≤ part 2 (L+1) top := by
  have h (j : Nat) : part 2 j top =
      (sum (signed j) fun i => sum (signed j) fun u => row 0 j top (i-1) (u-1)) := by
    change (sum (signed j) fun i => sum (signed j) fun u => row 2 j top i u) = _
    simp only [row_translate]
  rw [h,h]
  constructor
  · apply Rat.le_trans (shift_right L
      (fun i => sum (signed L) fun u => row 0 L top i (u-1))
      (fun i => sum_nonneg _ fun u _ => row_nn ..))
    apply sum_mono;intro i _
    apply Rat.le_trans (shift_right L (row 0 L top i) (row_nn _ _ _ _))
    exact sum_mono _ fun u _ => row_mono ..
  · apply Rat.le_trans (shift_left L
      (fun i => sum (signed L) fun u => row 0 L top i u)
      (fun i => sum_nonneg _ fun u _ => row_nn ..))
    apply sum_mono;intro i _
    apply Rat.le_trans (shift_left L (row 0 L top (i-1)) (row_nn _ _ _ _))
    exact sum_mono _ fun u _ => row_mono ..

theorem shift_center (L : Nat) : Close (center 2 L) (center 0 L) (2*tail L) := by
  have h (top : Bool) : Close (part 2 L top) (part 0 L top) (tail L) :=
    ⟨Rat.le_trans (shift_part L top).1 (part_tail (by decide) top (Nat.le_succ _)),
      Rat.le_trans (shift_part L top).2 (part_tail (by decide) top (Nat.le_succ _))⟩
  have g := (h false).scale (center_unit 2 L).1
  have h1 := Rat.mul_le_mul_of_nonneg_right (center_unit 2 L).2 (Rat.le_of_lt (tail_pos L))
  have h2 := Rat.mul_le_mul_of_nonneg_right (part_ge 0 L) (Rat.le_of_lt (tail_pos L))
  rw [center_mul] at g
  have he := h true
  rw [← center_mul 0 L] at he
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos 0 L) <;> grind


theorem tail_geom (L : Nat) : tail L ≤ 262656*q L := by
  have h1 := q_mono (show L ≤ L*(L+1) by rw [Nat.mul_succ];omega)
  have h2 := q_mono (show L ≤ (L+1)*(L+1) by rw [Nat.succ_mul];omega)
  have := q_nn L
  unfold tail;grind

theorem part_max (s L : Nat) (hs : s ≤ 2) : part s L false ≤ 300000 := by
  have h := part_tail hs false (Nat.zero_le L)
  have hh : part s 0 false ≤ 4 := by
    have : atom s 0 = 1 := by simp only [atom,gauss,Int.zero_mul,Int.toNat_zero,q_zero]
    simp only [part,signed,sum,Rat.add_zero,this,Rat.one_mul,inner_den,piSum,unsigned,pi_zero]
    exact recip_bound _
  have ht := tail_geom 0
  rw [q_zero] at ht
  grind

theorem deficit (s L : Nat) (hs : s ≤ 2) : 1/4 ≤ part s L false - part s L true := by
  have eq (n : Nat) : part s n false - part s n true =
      box n (fun i j u v t => embed s false i j u v t - embed s true i j u v t) := by
    rw [box_sub,embed_part,embed_part]
  rw [eq]
  apply Rat.le_trans _ (box_mono (Nat.zero_le L) _)
  · rw [← eq]
    have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  · intro i j u v t
    apply (Rat.le_iff_sub_nonneg _ _).mp
    unfold embed
    split
    · split
      · apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
        apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
        simp only [integrand, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
        exact (int_unit (x s i u) t true).2
      · exact Rat.le_refl
    · exact Rat.le_refl

theorem interior (s L : Nat) (hs : s ≤ 2) (hL : 1 ≤ L) :
    1/1200000 ≤ center s L ∧ center s L ≤ 1 - 1/1200000 := by
  have h : 1/4 ≤ part s 1 true := by
    have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  have hf := part_mono s true hL
  have hd := deficit s L hs
  have hm := part_max s L hs
  have hx := center_mul s L
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos s L) <;> grind

theorem lower_le {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z) (L : Nat) :
    p.lower L ≤ z := by
  by_cases hc : p.lower L ≤ z
  · exact hc
  · have hh := h z (p.lower_mem (L := L) (Rat.not_le.mp hc))
    exact False.elim (Rat.lt_irrefl hh)

theorem cut_unit {p : Params} {z : Rat} (h : p.meanCut z) : z < 1 := by
  obtain ⟨L,b,hb,hu,hz⟩ := h
  have h1 := hu L
  have h2 := (p.unit L).2
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  grind

theorem approx_above {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z)
    (hz : z ≤ 1) (L : Nat) :
    1-z ≤ approx p L + (32*boxError p L + tail L) := by
  have h1 := lower_le h L
  have h2 := p.denom_pos L
  have ht := tail_pos L
  have h3 := Rat.mul_le_mul_of_nonneg_right h1
    (show 0 ≤ p.partialSum false L + tail L by grind)
  unfold Params.lower at h3
  rw [Rat.div_mul_cancel (by grind)] at h3
  have h4 := Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt ht)
  have h5 := failure_box p L
  have hm := mass_lower p L
  change 1 ≤ p.partialSum false L at hm
  unfold Close at h5
  have h6 := Rat.mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 32*boxError p L + tail L by grind)
  apply Rat.le_of_mul_le_mul_right _ h2
  grind

theorem approx_below {p : Params} {z : Rat} (h : p.meanCut z) (L : Nat) :
    approx p L ≤ 1-z + (32*boxError p L + tail L) := by
  have h1 := p.upper_bound h L
  have h2 := p.denom_pos L
  have ht := tail_pos L
  have h3 := (Rat.lt_div_iff h2).mp h1
  have h5 := failure_box p L
  have hm := mass_lower p L
  change 1 ≤ p.partialSum false L at hm
  unfold Close at h5
  have h6 := Rat.mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 32*boxError p L + tail L by grind)
  apply Rat.le_of_mul_le_mul_right _ h2
  grind

theorem squares (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (L : Nat) :
    center 0 L * center 0 L + 1/100000 ≤ center 1 L * center 1 L +
      500000000000000 * q L := by
  obtain ⟨z,hz,he⟩ := all_even verified L
  have h1 := approx_above hz (by have := cut_unit he; grind) L
  have h2 := approx_below he L
  have ht := tail_geom L
  have := q_nn L
  change 1-z ≤ center 1 L * center 1 L + (32*(134217728 * 152 * (q L + q L) * 162) + tail L) at h1
  change center 0 L * center 0 L ≤ 1-(z + 1/100000) + (32*(134217728 * 152 * (q L + q L) * 162) + tail L) at h2
  grind


/-- Cauchy representatives for the three failure probabilities. -/
def code (j L : Nat) :=
  if j = 0 then center 0 L * center 0 L
  else if j = 1 then center 0 L * center 1 L
  else center 1 L * center 1 L

def branch (n m : Nat) := n%2 + (n+m)%2

theorem branch_le (n m : Nat) : branch n m ≤ 2 := by unfold branch;omega

theorem geometric_mean (L : Nat) :
    code 1 L * code 1 L = code 0 L * code 2 L := by
  simp only [code, ↓reduceIte]
  grind

theorem separation (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) :
    center 0 L + 1/400000 ≤ center 1 L := by
  have h0 := squares verified L
  have hq := q_mono hL
  have he : 500000000000000*q 100 ≤ 1/200000 := by decide +kernel
  have hu := center_unit 0 L
  have hv := center_unit 1 L
  have h1 : center 0 L ≤ center 1 L := by
    by_cases hx : center 1 L ≤ center 0 L
    · have := prod_le hv.1 hv.1 hx hx
      grind
    · exact (Rat.le_of_lt (Rat.not_le.mp hx))
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (show center 0 L + center 1 L ≤ 2 by grind)
    (show 0 ≤ center 1 L - center 0 L by grind)
  grind

theorem ordered (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) :
    code 0 L + 1/480000000000 ≤ code 1 L ∧
    code 1 L + 1/480000000000 ≤ code 2 L := by
  have h := separation verified hL
  have hh := interior 0 L (by decide) (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left h (center_unit 0 L).1
  have h2 := Rat.mul_le_mul_of_nonneg_left h (center_unit 1 L).1
  simp only [code,↓reduceIte]
  grind

theorem product_close {a b c d e : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (h : Close a b e) (g : Close c d e) :
    Close (a*c) (b*d) (2*e) := by
  have he : 0 ≤ e := by unfold Close at h; grind
  have hh := g.product h ha.1 hd.1 ha.2 hd.2 he he
  rw [Rat.mul_comm c a,Rat.mul_comm d b] at hh
  exact hh.enlarge (by grind)

theorem code_close (j : Nat) {L J : Nat} (h : L ≤ J) :
    Close (code j J) (code j L) (2*tail L) := by
  unfold code
  split
  · exact product_close (center_unit ..) (center_unit ..) (center_close (by decide) h)
      (center_close (by decide) h)
  · split <;> exact product_close (center_unit ..) (center_unit ..) (center_close (by decide) h)
      (center_close (by decide) h)

theorem shift_equiv (p : Params) (L : Nat) :
    Close (approx p L) (code (p.s + (upar p)%2) L) (2*tail L) := by
  have h := p.hs
  have he := p.he
  have hm := (shift_center L).scale (center_unit 1 L).1
  have ht := tail_pos L
  have hh := Rat.mul_le_mul_of_nonneg_right (center_unit 1 L).2 (Rat.le_of_lt ht)
  obtain ⟨s,e,d,hs,he'⟩ := p
  have h1 : s=0 ∨ s=1 := by omega
  have h2 : e=0 ∨ e=1 := by omega
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
    simp only [approx,upar,code,Nat.reduceAdd,Nat.reduceMod,↓reduceIte,Close] <;>
    unfold Close at hm <;> grind

theorem two_parameter {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hs : (r p n)%2 = p.s) (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (code (branch n (m p)) L)
      (400000000000000 * (q (n/2)+q (m p/2))) := by
  have hx : branch n (m p) = p.s + (upar p)%2 := by
    unfold branch upar m
    unfold r m at hs
    omega
  have hq := q_mono (show p.d ≤ L by unfold r m at hl; omega)
  have ht := tail_geom L
  have := q_nn p.d
  have := q_nn (n/2)
  have he := p.he
  rw [hx,show m p/2=p.d by unfold m;omega]
  exact ((joint_rate hn hg hgf hl).trans (shift_equiv p L)).enlarge (by grind)


/-- Parameters of a concrete instance are
supplied by the group counting theorem. obs is a failure probability. -/
def Rate (obs : Nat → Nat → Rat) :=
  ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
    Close (obs n m) (code (branch n m) L) (K * (q (n/2) + q (m/2)))

def Observation (obs : Nat → Nat → Rat) (K : Rat) :=
  ∀ n m' : Nat, 2 ≤ n →
  ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
    Close (obs n m') (1-finiteMean p n g) (K*q (n/2))

theorem rate {obs : Nat → Nat → Rat} {K : Rat} (hK : 0 ≤ K)
    (h : Observation obs K) : Rate obs := by
  refine ⟨K+400000000000000, by grind, ?_⟩
  intro n m' L hn hL
  obtain ⟨p,g,hm,hs,hg,hgf,hc⟩ := h n m' hn
  subst m'
  have hx := two_parameter (L := L) hn hs hg hgf hL
  have := Rat.mul_nonneg hK (q_nn (m p/2))
  exact (hc.trans hx).enlarge (by grind)

theorem external_rate {obs : Nat → Nat → Rat}
    (h : ∀ n m' : Nat, 2 ≤ n →
      ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
        obs n m' = 1-finiteMean p n g) : Rate obs := by
  apply rate (K := 0) (by decide +kernel)
  intro n m' hn
  obtain ⟨p,g,hm,hs,hg,hgf,hc⟩ := h n m' hn
  exact ⟨p,g,hm,hs,hg,hgf,by unfold Close; rw [hc];grind⟩

/-- Adapter for the two endpoint inequalities of InternalBounds.outside_to_all. -/
theorem outside_error {n : Nat} {o f : Rat} (h : o ≤ f)
    (he : (2:Rat)^(n/2) * (f-o) ≤ 512) :
    Close (1-f) (1-o) (512*q (n/2)) := by
  have hx := Rat.mul_le_mul_of_nonneg_left he (q_nn (n/2))
  have hq := q_clear (n/2)
  rw [Rat.natCast_pow, Rat.natCast_ofNat, Rat.mul_comm] at hq
  rw [← Rat.mul_assoc, hq,Rat.one_mul] at hx
  have := q_nn (n/2)
  unfold Close;grind

theorem all_rate {sd : Nat → Nat → Rat}
    (h : ∀ n m' : Nat, 2 ≤ n →
      ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
        finiteMean p n g ≤ sd n m' ∧ (2:Rat)^(n/2) * (sd n m' - finiteMean p n g) ≤ 512) :
    Rate (fun n m' => 1-sd n m') := by
  apply rate (K := 512) (by decide +kernel)
  intro n m' hn
  obtain ⟨p,g,hm,hs,hg,hgf,hl,hu⟩ := h n m' hn
  exact ⟨p,g,hm,hs,hg,hgf,outside_error hl hu⟩

def Regular (v : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (v i) (v j) ε

def Same (v w : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ L, N ≤ L → Close (v L) (w L) ε

def Cluster (obs : Nat → Nat → Rat) (v : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ n m L, N ≤ n ∧ N ≤ m ∧ N ≤ L ∧ Close (obs n m) (v L) ε

theorem center_regular (s : Nat) (hs : s ≤ 2) : Regular (center s) := by
  intro ε he
  obtain ⟨N,hN⟩ := tail_small ε he
  refine ⟨N,fun i j hi hj => ?_⟩
  cases Nat.le_total i j with
  | inl h => exact (center_close hs h).symm.enlarge (Rat.le_of_lt (hN _ hi))
  | inr h => exact (center_close hs h).enlarge (Rat.le_of_lt (hN _ hj))

theorem code_regular (j : Nat) : Regular (code j) := by
  intro ε he
  obtain ⟨N,hN⟩ := tail_small (ε/2) (by grind)
  refine ⟨N,fun i k hi hk => ?_⟩
  cases Nat.le_total i k with
  | inl h => exact (code_close j h).symm.enlarge (by have := hN _ hi;grind)
  | inr h => exact (code_close j h).enlarge (by have := hN _ hk;grind)


theorem near {obs : Nat → Nat → Rat} (h : Rate obs) (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ n m L, N ≤ n → N ≤ m → n+m ≤ L →
      Close (obs n m) (code (branch n m) L) ε := by
  obtain ⟨K,hK,h⟩ := h
  have hε : 0 < ε / K := (Rat.lt_div_iff hK).mpr (by grind)
  obtain ⟨N,hN⟩ := q_small _ hε
  refine ⟨2*N+2,fun n m L hn hm hL => (h n m L (by omega) hL).enlarge ?_⟩
  have h1 := (Rat.lt_div_iff hK).mp (hN (n/2) (by omega))
  have h2 := (Rat.lt_div_iff hK).mp (hN (m/2) (by omega))
  grind

def Often (v : Nat → Rat) (j : Nat) :=
  ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ L, N ≤ L ∧ Close (v L) (code j L) ε

private theorem bad {v : Nat → Rat} {j : Nat} (h : ¬Often v j) :
    ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ L, N ≤ L → ¬Close (v L) (code j L) ε := by
  unfold Often at h
  obtain ⟨ε,h⟩ := Classical.not_forall.mp h
  obtain ⟨he,h⟩ := Classical.not_imp.mp h
  obtain ⟨N,hN⟩ := Classical.not_forall.mp h
  exact ⟨ε,he,N,fun L hL hc => hN ⟨L,hL,hc⟩⟩

theorem pick {obs : Nat → Nat → Rat} {v : Nat → Rat}
    (h : Rate obs) (hv : Regular v) (hc : Cluster obs v) :
    ∃ j, j ≤ 2 ∧ Often v j := by
  apply Classical.byContradiction; intro hf
  obtain ⟨e0,h0,N0,f0⟩ := bad (j := 0) (v := v) (fun h0 => hf ⟨0,by decide,h0⟩)
  obtain ⟨e1,h1,N1,f1⟩ := bad (j := 1) (v := v) (fun h1 => hf ⟨1,by decide,h1⟩)
  obtain ⟨e2,h2,N2,f2⟩ := bad (j := 2) (v := v) (fun h2 => hf ⟨2,by decide,h2⟩)
  let ε := min e0 (min e1 e2) / 3
  have he : 0 < ε ∧ ε+ε+ε ≤ e0 ∧ ε+ε+ε ≤ e1 ∧ ε+ε+ε ≤ e2 := by unfold ε;grind
  obtain ⟨N,hN⟩ := near h ε he.1
  obtain ⟨M,hM⟩ := hv ε he.1
  obtain ⟨n,m,L,hn,hm,hL,hx⟩ := hc ε he.1 (N0+N1+N2+N+M)
  let J := L+n+m
  have hJ : L ≤ J ∧ n+m ≤ J := by unfold J;omega
  have hy := hN n m J (by omega) (by omega) hJ.2
  have hz := hM J L (by omega) (by omega)
  have hg := (hz.trans hx.symm).trans hy
  have hh := branch_le n m
  have hd : branch n m = 0 ∨ branch n m = 1 ∨ branch n m = 2 := by omega
  rcases hd with h'|h'|h' <;> rw [h'] at hg
  · exact f0 J (by omega) (hg.enlarge he.2.1)
  · exact f1 J (by omega) (hg.enlarge he.2.2.1)
  · exact f2 J (by omega) (hg.enlarge he.2.2.2)

theorem often_same {v : Nat → Rat} {j : Nat} (hv : Regular v) (h : Often v j) :
    Same v (code j) := by
  intro ε he
  have hε : 0 < ε/3 := by grind
  obtain ⟨N,hN⟩ := hv _ hε
  obtain ⟨M,hM⟩ := code_regular j _ hε
  obtain ⟨L,hL,hx⟩ := h _ hε (N+M)
  refine ⟨N+M, fun J hJ => ?_⟩
  have h1 := hN J L (by omega) (by omega)
  have h2 := hM L J (by omega) (by omega)
  exact ((h1.trans hx).trans h2).enlarge (by grind)

theorem occurs (j N : Nat) (hj : j ≤ 2) :
    ∃ n m, N ≤ n ∧ N ≤ m ∧ branch n m = j := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  unfold branch
  rcases h with rfl|rfl|rfl
  · exact ⟨2*N,2*N,by omega⟩
  · exact ⟨2*N,2*N+1,by omega⟩
  · exact ⟨2*N+1,2*N,by omega⟩

theorem same_cluster {obs : Nat → Nat → Rat} {v : Nat → Rat} {j : Nat}
    (h : Rate obs) (hj : j ≤ 2) (hc : Same v (code j)) : Cluster obs v := by
  intro ε he N
  have hε : 0 < ε/2 := by grind
  obtain ⟨M,hM⟩ := near h _ hε
  obtain ⟨K,hK⟩ := hc _ hε
  obtain ⟨n,m,hn,hm,hj⟩ := occurs j (N+M+K) hj
  have hx := hM n m (n+m) (by omega) (by omega) (Nat.le_refl _)
  rw [hj] at hx
  exact ⟨n,m,n+m,by omega,by omega,by omega,
    (hx.trans (hK _ (by omega)).symm).enlarge (by grind)⟩

/-- Every limit point of any regular rational representative is one
of the three products. Each of the products occurs at arbitrarily
large n and m. -/
theorem cluster_iff {obs : Nat → Nat → Rat} {v : Nat → Rat} (h : Rate obs) (hv : Regular v) :
    Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j) := by
  constructor
  · intro hc
    obtain ⟨j,hj,hj'⟩ := pick h hv hc
    exact ⟨j,hj,often_same hv hj'⟩
  · rintro ⟨j,hj,hc⟩
    exact same_cluster h hj hc


theorem code_different (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j) :
    ¬Same (code i) (code j) := by
  intro he
  obtain ⟨N,hN⟩ := he (1/960000000000) (by decide +kernel)
  have hx := hN (N+100) (by omega)
  have ht := ordered verified (L := N+100) (by omega)
  have h1 : i=0 ∨ i=1 ∨ i=2 := by omega
  have h2 : j=0 ∨ j=1 ∨ j=2 := by omega
  unfold Close at hx
  rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl <;> grind

theorem cluster_all {obs : Nat → Nat → Rat} (h : Rate obs) (j : Nat) (hj : j ≤ 2) :
    Cluster obs (code j) :=
  same_cluster h hj (by
    intro ε he
    exact ⟨0,fun _ _ => by unfold Close;grind⟩)

/-- In the Cauchy presentation, exactly three distinct limits.
Regular representatives model a real number up to Same, and the
middle value satisfies the geometric-mean identity pointwise. -/
theorem exactly_three (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {obs : Nat → Nat → Rat} (h : Rate obs) :
    (∀ v, Regular v → (Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j))) ∧
    (∀ j, j ≤ 2 → Regular (code j) ∧ Cluster obs (code j)) ∧
    (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Same (code i) (code j)) ∧
    (∀ L, code 1 L * code 1 L = code 0 L * code 2 L) :=
  ⟨fun _ hv => cluster_iff h hv,fun j hj => ⟨code_regular j,cluster_all h j hj⟩,
    fun _ _ hi hj hne => code_different verified hi hj hne,geometric_mean⟩

theorem parity_formula (n m L : Nat) :
    code (branch n m) L = center (n%2) L * center ((n+m)%2) L := by
  have h1 : n%2=0 ∨ n%2=1 := by omega
  have h2 : (n+m)%2=0 ∨ (n+m)%2=1 := by omega
  unfold branch
  rcases h1 with h|h <;> rcases h2 with g|g <;> rw [h,g] <;>
    first | rfl | exact Rat.mul_comm _ _

theorem rate_formula {obs : Nat → Nat → Rat} (h : Rate obs) :
    ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
      Close (obs n m) (center (n%2) L * center ((n+m)%2) L)
        (K * (q (n/2)+q (m/2))) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun n m L hn hL => by rw [← parity_formula]; exact h n m L hn hL⟩

end Dicyclic.Growth

end
section -- Series7

/-!
Transport all four integer certificates to strict bounds on the infinite
positive-series ratios. The two convolutions use the sums of shifted
upper coordinates and flag gaps. The substitution i ↦ j-i is justified
inside the triangular summation domain.
-/

namespace Dicyclic.Tails

set_option maxHeartbeats 600000

private theorem group7 (f : Nat → Nat → Rat) (p : Nat) (hp : p < 29) :
    R 15 (fun i => R 15 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0) := by
  rw [R_pad (show 15 ≤ 29 by decide), R_pad (show p+1 ≤ 29 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 14 ∧ i ≤ p ∧ p-i ≤ 14
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 15 (fun j => if p = i+j then f i j else 0) =
        R 15 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 15
    · have hx : R 15 (fun j => if p = i+j then f i j else 0) = R 15 (fun _ => 0) :=
        R_ext 15 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem conv7 (f : Nat → Nat → Rat) :
    R 15 (fun i => R 15 (fun j => f i j)) =
    R 29 (fun p => R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)) := by
  calc
    _ = R 15 (fun i => R 15 fun j => R 29 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 29 by omega) (fun _ => f i j)).symm
    _ = R 15 (fun i => R 29 fun p => R 15 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group7 f)


def offset7 (n : Nat) := (n : Int) - 7

theorem signed_align7 (f : Int → Rat) :
    sum (signed 7) f = R 15 (fun i => f (offset7 i)) := by
  rw [show signed 7 = [7,-7,6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] by decide +kernel]
  simp only [sum, offset7]
  grind

theorem unsigned_align7 (f : Nat → Rat) : sum (unsigned 7) f = R 8 f := by
  rw [show unsigned 7 = [7,6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel]
  simp only [sum]
  grind

def pair7 (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 14 ∧ p-i ≤ 14 then f i (p-i) else 0)

theorem swapConv7 (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair7 p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair7 p fun i u => f i u j) := by
  unfold pair7
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 14 ∧ p-i ≤ 14
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]


def params7 (s e : Nat) (hs : s ≤ 1) (he : e ≤ 1) : Params := ⟨s,e,0,hs,he⟩

private theorem flip7 (j : Nat) (hj : j ≤ 14) (f : Nat → Rat) :
    R 15 (fun i => if i ≤ j then f i else 0) =
      R 15 (fun a => if a ≤ j then f (j-a) else 0) := by
  calc
    _ = R 15 (fun i => R 15 fun a => if i+a = j then f i else 0) := by
      apply R_ext; intro i _
      split
      next hi =>
        have h : R 15 (fun a => if i+a = j then f i else 0) =
            R 15 (fun a => if a = j-i then f i else 0) := by
          apply R_ext; intro a _
          split <;> split <;> first | rfl | omega
        rw [h, R_delta (by omega)]
      next hi =>
        have h : R 15 (fun a => if i+a = j then f i else 0) = R 15 (fun _ => 0) :=
          R_ext _ fun a _ => by rw [ite_eq_right (by omega)]
        rw [h,R_nil]
    _ = _ := by
      rw [R_swap]
      apply R_ext; intro a _
      split
      next ha =>
        have h : R 15 (fun i => if i+a = j then f i else 0) =
            R 15 (fun i => if i = j-a then f i else 0) := by
          apply R_ext; intro i _
          split <;> split <;> first | rfl | omega
        rw [h, R_delta (by omega)]
      next ha =>
        have h : R 15 (fun i => if i+a = j then f i else 0) = R 15 (fun _ => 0) :=
          R_ext _ fun a _ => by rw [ite_eq_right (by omega)]
        rw [h,R_nil]

def at7 (p : Params) (top : Bool) (j w i u : Nat) :=
  R 8 fun t => p.kernel top (offset7 i) (offset7 j) (offset7 u) (offset7 w) t

def grouped7 (p : Params) (top : Bool) (j w a b : Nat) :=
  if a ≤ j ∧ b ≤ w then at7 p top j w (j-a) (w-b) else 0

private theorem replace7 {p : Params} (hd : p.d = 0) (top : Bool) {j w : Nat}
    (hj : j ≤ 14) (hw : w ≤ 14) :
    R 15 (fun i => R 15 fun u => at7 p top j w i u) =
      R 15 (fun a => R 15 fun b => grouped7 p top j w a b) := by
  have hz (i u : Nat) (h : ¬(i ≤ j ∧ u ≤ w)) : at7 p top j w i u = 0 := by
    have hn : ¬(p.ok (offset7 i) (offset7 j) ∧ p.ok (offset7 u) (offset7 w)) := by
      unfold Params.ok offset7
      rw [hd]; omega
    cases top <;> simp only [at7, Params.kernel, Params.mass, ite_eq_right hn,
      Rat.zero_mul, Bool.false_eq_true, ↓reduceIte, R_nil]
  calc
    _ = R 15 (fun i => if i ≤ j then
          R 15 (fun u => if u ≤ w then at7 p top j w i u else 0) else 0) := by
      apply R_ext; intro i _
      split
      next hi =>
        apply R_ext; intro u _
        split
        · rfl
        · exact hz _ _ (by omega)
      next hi =>
        rw [← R_nil 15]
        exact R_ext _ fun u _ => hz _ _ (by omega)
    _ = _ := by
      rw [flip7 j hj]
      apply R_ext; intro a _
      by_cases ha : a ≤ j
      · simp only [grouped7, ha, true_and, ↓reduceIte]
        exact flip7 w hw _
      · simp only [grouped7, ha, false_and, ↓reduceIte, R_nil]

theorem box_groups7 {p : Params} (hd : p.d = 0) (top : Bool) :
    p.partialSum top 7 = R 29 (fun m => R 29 (fun l =>
      pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by
  have hx : p.partialSum top 7 =
      R 15 (fun j => R 15 fun w => R 15 fun a => R 15 fun b => grouped7 p top j w a b) := by
    simp only [Params.partialSum, box, signed_align7, unsigned_align7]
    rw [R_swap]
    apply R_ext; intro j hj
    calc
      _ = R 15 (fun i => R 15 fun w => R 15 fun u => at7 p top j w i u) :=
        R_ext _ fun i _ => R_swap _ _ _
      _ = _ := by rw [R_swap]; exact R_ext _ fun w hw => replace7 hd top (by omega) (by omega)
  rw [hx, conv7]
  apply R_ext; intro m _
  rw [← swapConv7]
  unfold pair7
  apply R_ext; intro j _
  split
  · exact conv7 _
  · rfl

open Dicyclic.Bounds
private theorem flag_scale7 {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale7 {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear7 (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind


def cell7 (s e p l t : Nat) (top : Bool) : Rat :=
  let h := t + (p-(14+s+e))
  let k := t + (14+s+e-p)
  let c := h+e
  let r := k+l
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear7 {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28)
    (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    (Bounds.summand s e p l t top : Rat) = (Bounds.K : Rat) * cell7 s e p l t top := by
  let h := t + (p-(14+s+e))
  let k := t + (14+s+e-p)
  let c := h+e
  let r := k+l
  let num := if top then 2^(r*c)+(2^k-1)*Bounds.hit r c else 2^k*2^(r*c)
  have hh : Bounds.summand s e p l t top * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
      Bounds.K * num * 2^(tri h) * 2^(tri k) := Bounds.summand_exact hs he hp hl ht top
  rw [term_scale7 hh, Nat.add_assoc, q_add]
  change _ = (Bounds.K : Rat) * (q (h*k) * (recip h * recip k) * (if top then factor k r c else 1))
  unfold num
  cases top
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.natCast_mul]
    rw [q_add k]
    have := q_clear k
    have := q_clear (r*c)
    grind
  · simp only [↓reduceIte]
    rw [← mean_clear7]
    grind

def flag7 (s e j a : Nat) : Rat :=
  gauss (1-(s : Int)) (offset7 (j-a)) * gauss (1-(s : Int)-e) (offset7 j) * recip a

theorem flag_clear7 {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hj : j ≤ 14) (ha : a ≤ j) :
    (Bounds.weight s e j a : Rat) = (Bounds.W : Rat) * flag7 s e j a := by
  let x := offset7 (j-a)
  let y := offset7 j
  have h0 := (Bounds.exponent_correct hs he hj ha).1
  have h1 : (Bounds.exponent s e j a : Int) = x*(x+(1-s)) + y*(y+(1-s-e)) := by
    rw [h0, Bounds.signed]
    have hx : x = y - a := by unfold x y offset7; omega
    rw [hx]
    unfold y offset7
    grind
  have hp (z a : Int) (hl : -1 ≤ a) (hr : a ≤ 1) : 0 ≤ z*(z+a) := by
    by_cases hz : z = 0
    · subst z; simp
    by_cases h : 0 < z
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hu := hp x (1-s) (by omega) (by omega)
  have hv := hp y (1-s-e) (by omega) (by omega)
  have hx : Bounds.exponent s e j a =
      (x*(x+(1-s))).toNat + (y*(y+(1-s-e))).toNat := by omega
  rw [flag_scale7 (Bounds.weight_exact hs he hj ha), hx, q_add]
  rfl


open Dicyclic.Bounds

theorem center7 {s e j w a b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (ha : a ≤ j) (hb : b ≤ w)
    (top : Bool) : at7 (params7 s e hs he) top j w (j-a) (w-b) =
      flag7 s e j a * flag7 s e w b * R 8 (fun t => cell7 s e (j+w) (a+b) t top) := by
  let p := params7 s e hs he
  unfold at7
  rw [← R_left]
  apply R_ext; intro t _
  have hi : p.ok (offset7 (j-a)) (offset7 j) ∧ p.ok (offset7 (w-b)) (offset7 w) := by
    unfold Params.ok offset7 p params7; dsimp; omega
  let h := t + (j+w-(14+s+e))
  let k := t + (14+s+e-(j+w))
  have hh : p.h (offset7 j) (offset7 w) t = h := by
    unfold Params.h offset7 p h params7; dsimp; omega
  have hk : p.k (offset7 j) (offset7 w) t = k := by
    unfold Params.k offset7 p k params7; dsimp; omega
  have hg {m n : Nat} (hn : n ≤ m) : p.gap (offset7 (m-n)) (offset7 m) = n := by
    unfold Params.gap offset7 p params7; dsimp; omega
  have hr : p.rows (offset7 (j-a)) (offset7 j) (offset7 (w-b)) (offset7 w) t =
      k + (a+b) := by
    unfold Params.rows
    rw [hg ha,hg hb,hk,Nat.add_assoc]
  have hc : p.cols (offset7 j) (offset7 w) t = h+e := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset7 (j-a)) (offset7 j) (offset7 (w-b)) (offset7 w) t =
      factor k (k+(a+b)) (h+e) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int)-e := rfl
  unfold Params.kernel Params.mass Params.bare flag7 cell7
  rw [ite_eq_left hi, hh,hk,hg ha,hg hb,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem grouped_zero7 (r : Params) (top : Bool) {p l : Nat} (hl : p < l) :
    pair7 p (fun j w => pair7 l (fun a b => grouped7 r top j w a b)) = 0 := by
  unfold pair7
  apply Eq.trans _ (R_nil (p+1))
  apply R_ext; intro j hj
  split
  · apply Eq.trans _ (R_nil (l+1))
    apply R_ext; intro a ha
    split
    · simp only [grouped7, ite_eq_right (show ¬(a ≤ j ∧ l-a ≤ p-j) by omega)]
    · rfl
  · rfl

theorem box_triangle7 {p : Params} (hd : p.d = 0) (top : Bool) :
    p.partialSum top 7 = R 29 (fun m => R (m+1) (fun l =>
      pair7 m (fun j w => pair7 l (fun a b => grouped7 p top j w a b)))) := by
  rw [box_groups7 hd top]
  apply R_ext; intro m hm
  rw [R_pad (show m+1 ≤ 29 by omega)]
  apply R_ext; intro l _
  split
  · rfl
  · exact grouped_zero7 p top (by omega)

theorem scaled_mass7 {s e p l : Nat} (hs : s ≤ 1) (he : e ≤ 1) (hp : p ≤ 28)
    (hl : l ≤ p) (top : Bool) :
    ((Bounds.mass s e p l * Bounds.sigma 8 (fun b => Bounds.summand s e p l b top) : Nat) : Rat) =
    (Bounds.scale : Rat) * pair7 p (fun j w =>
      pair7 l (fun a b => grouped7 (params7 s e hs he) top j w a b)) := by
  have hx : (Bounds.sigma 8 (fun b => Bounds.summand s e p l b top) : Rat) =
      (Bounds.K : Rat) * R 8 (fun b => cell7 s e p l b top) := by
    rw [R_cast, ← R_left]
    exact R_ext _ fun b hb => cell_clear7 hs he hp hl (by omega) top
  rw [Rat.natCast_mul, hx, Bounds.mass, R_cast]
  unfold pair7
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro j hj
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (l+1)]
    apply R_ext; intro a ha
    by_cases h : a ≤ j ∧ l-a ≤ p-j
    · have ht : a ≤ 14 ∧ l-a ≤ 14 := by omega
      have heq := center7 hs he h.1 h.2 top
      rw [show j+(p-j) = p by omega, show a+(l-a) = l by omega] at heq
      simp only [ite_eq_left ht, grouped7, ite_eq_left h, heq, Rat.natCast_mul,
        flag_clear7 hs he hi.1 h.1,flag_clear7 hs he hi.2 h.2,
        Bounds.scale]
      grind
    · simp only [grouped7, ite_eq_right h, Rat.natCast_ofNat, Rat.zero_mul, ite_self, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

theorem trunc_clear7 {s e : Nat} (hs : s ≤ 1) (he : e ≤ 1) (top : Bool) :
    (Bounds.truncated s e top : Rat) =
      (Bounds.scale : Rat) * (params7 s e hs he).partialSum top 7 := by
  rw [Bounds.truncated, R_cast, box_triangle7 (by rfl) top, ← R_left]
  apply R_ext; intro p hp
  rw [Bounds.subtotal, R_cast, ← R_left]
  exact R_ext _ fun l hl => scaled_mass7 hs he (by omega) (by omega) top


open Dicyclic.Bounds

theorem scaled_tail7 : (Bounds.tail : Rat) = (Bounds.scale : Rat) * Tails.tail 7 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) Bounds.tail_exact.1
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 64)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^8+81 : Nat) : Rat) * q 64 = Tails.tail 7 :=
    by decide +kernel
  rw [← h]
  grind

def certifies7 (p : Params) (b : Nat) :=
  p.meanCut ((b : Rat) / 1000000000000) ∧
  ∃ x : Rat, (∀ y, p.meanCut y → y < x) ∧ x < ((b : Rat)+1)/1000000000000

private theorem clear7 {a b c t x : Rat} (hb : 0 < b) (ht : 0 < t) (hx : 0 ≤ x)
    (hl : c * (x*b + x*t) < x*a * 1000000000000)
    (hu : (x*a + x*t) * 1000000000000 < (c+1) * (x*b)) :
    c/1000000000000 < a/(b+t) ∧ (a+t)/b < (c+1)/1000000000000 := by
  have hd : (0:Rat) < 1000000000000 := by decide +kernel
  have hp : 0 < b+t := by grind
  constructor
  · apply (Rat.lt_div_iff hp).mpr
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
    have hv := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
    apply Rat.lt_of_mul_lt_mul_left _ hx
    grind
  · apply (Rat.lt_div_iff hd).mpr
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    have hv := Rat.div_mul_cancel (a := a+t) (Rat.ne_of_gt hb)
    apply Rat.lt_of_mul_lt_mul_left _ hx
    grind

theorem interval7 {s e b : Nat} (hs : s ≤ 1) (he : e ≤ 1) (h : Bounds.bracket s e b) :
    certifies7 (params7 s e hs he) b := by
  let p := params7 s e hs he
  have hl := Rat.natCast_lt_natCast.mpr h.1
  have hu := Rat.natCast_lt_natCast.mpr h.2
  simp only [Rat.natCast_mul, Rat.natCast_add, show (10:Nat)^12 = 1000000000000 by decide,
    Rat.natCast_ofNat, trunc_clear7 hs he, scaled_tail7] at hl hu
  have hg := clear7 (p.denom_pos 7) (tail_pos 7) Rat.natCast_nonneg hl hu
  exact ⟨p.lower_mem (L := 7) hg.1, p.upper 7, fun y hy => p.upper_bound hy 7, hg.2⟩

/-- Strict 12-digit intervals for the four infinite ratios in §6.1. -/
theorem all_four :
    certifies7 (params7 0 0 (by decide) (by decide)) 641282638668 ∧
    certifies7 (params7 1 0 (by decide) (by decide)) 640855225347 ∧
    certifies7 (params7 0 1 (by decide) (by decide)) 644055151948 ∧
    certifies7 (params7 1 1 (by decide) (by decide)) 644055151948 :=
  ⟨interval7 _ _ Bounds.even_zero, interval7 _ _ Bounds.odd_zero,
   interval7 _ _ Bounds.even_nonzero, interval7 _ _ Bounds.odd_nonzero⟩

end Dicyclic.Tails

end
section -- MatrixMean

/-! Restrict an independent matrix to the kernel of the first matrix.
A change of coordinates followed by column selection gives the exact
conditional law, including the zero-dimensional cases. -/
namespace Dicyclic.MatrixMean

open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw Dicyclic.KernelLaw
open Dicyclic.Tails
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X A : Type} [IntModule A] {U : A → Prop} {l k c j d : Nat}

theorem permutation (s : Domain X) (f : X → X) (hi : Function.Injective f) (w : X → Nat) :
    s.sum (fun x => w (f x)) = s.sum w := by
  have hs := finite_surj s f hi
  let g (x : X) := Classical.choose (hs x)
  have hg (x : X) : f (g x)=x := Classical.choose_spec (hs x)
  exact s.reindex f g (fun _ => hi (hg _)) hg w

def change (e t : Basis U c) (N : Mat k c) : Mat k c :=
  Classical.choose (matrix_exists (fun x => act k c N (coord e (t.map x)))
    (fun x y => by rw [t.add,coord_add e (t.mem x) (t.mem y),act_add]))

theorem changed (e t : Basis U c) (N : Mat k c) (x : V c) :
    act k c (change e t N) x = act k c N (coord e (t.map x)) := by
  unfold change
  exact Classical.choose_spec (matrix_exists (fun x => act k c N (coord e (t.map x)))
    (fun x y => by rw [t.add,coord_add e (t.mem x) (t.mem y),act_add])) x

theorem change_inj (e t : Basis U c) :
    Function.Injective (change (k:=k) e t) := by
  intro N R he
  apply mat_ext
  intro x
  obtain ⟨y,hy⟩ := (t.range _).mp (e.mem x)
  have hx := congrArg (fun M => act k c M y) he
  simpa only [changed,hy,coord_map] using hx

def restrictedSize (M : Mat l c) (N : Mat k c) :=
  sz (vecDomain k) (fun y => ∃ x, act l c M x = zero l ∧ act k c N x = y)

theorem restriction (M : Mat l (j+d)) (e : Basis U (j+d))
    (b : Basis (ker e M) j) (t : Basis U (j+d))
    (ht : ∀ x, t.map (pad j d x) = b.map x) (N : Mat k (j+d)) :
    restrictedSize M N = imageSize (restrictCols k j d (change e t N)) := by
  unfold restrictedSize imageSize
  apply congrArg (sz (vecDomain k))
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu⟩ := (b.range _).mp ((ker_iff e M x).mpr hx)
    exact ⟨u,by rw [← act_pad,changed,ht,hu,coord_map]⟩
  · rintro ⟨x,rfl⟩
    refine ⟨coord e (b.map x),?_,by rw [← act_pad,changed,ht]⟩
    apply (ker_iff e M _).mp
    rw [map_coord e _ (ker_le e M _ (b.mem x))]
    exact b.mem _

theorem column_sum (M : Mat l (j+d)) (h : kerSize l (j+d) M = 2^j)
    (k : Nat) (w : Nat → Nat) :
    matrices k (j+d) (fun N => w (restrictedSize M N)) =
    2^(k*d) * matrices k j (fun R => w (imageSize R)) := by
  let D := Cover.freeDomain (j+d)
  obtain ⟨e⟩ := basis_exists D wbase (fun _ a => a) (Cover.free_W D)
  have he : sz D (ker e M) = 2^j := (ker_count e D M).trans h
  obtain ⟨b⟩ := basis_exists D (ker_base e M) (ker_le e M) he
  obtain ⟨t,ht⟩ := basis_extend D b wbase (ker_le e M) (fun _ a => a) (Cover.free_W D)
  simp only [restriction M e b t ht]
  rw [← mat_sum,permutation (matDomain k (j+d)) (change e t) (change_inj e t)
    (fun R => w (imageSize (restrictCols k j d R))),mat_sum]
  exact matrices_restrict k j d (fun R => w (imageSize R))

theorem image_rank (M : Mat k j) : imageSize M = 2^(j-nullity k j M) := by
  have h : 2^j = kerSize k j M * imageSize M := by
    rw [← vec_card,← sz_full,imageSize]
    apply uniform_fibers (vecDomain j) (vecDomain k) (act k j M) _ _ _
      (fun x _ => ⟨x,rfl⟩)
    rintro _ ⟨x,rfl⟩
    rw [vec_fiber,sz,vec_sum]
    rfl
  obtain ⟨hu,he⟩ := nullity_spec k j M
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (nullity k j M))
  rw [← Nat.pow_add,Nat.add_sub_of_le hu,← he,← h]

theorem image_q (M : Mat k j) :
    (imageSize M : Rat) = ((2^k : Nat) : Rat) * q (loss M) := by
  have he : imageSize M ≤ 2^k := by
    rw [← vec_card,← sz_full]
    exact sz_mono (fun _ _ => trivial)
  rw [image_rank] at he
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp he
  rw [LiftMaps.loss,image_rank,Nat.log2_two_pow,
    show (2^k : Nat) = 2^(j-nullity k j M)*2^(k-(j-nullity k j M)) by
      rw [← Nat.pow_add,Nat.add_sub_of_le le], Rat.natCast_mul,Rat.mul_assoc,q_clear,Rat.mul_one]


theorem average_all (k j : Nat) (g : Mat k j → Rat) :
    rs (matDomain k j) g = ((2^(k*j) : Nat) : Rat) * avg (matDomain k j) (fun _ => True) g := by
  rw [avg,sz_full,mat_card,Rat.mul_comm,Rat.div_mul_cancel
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),sel]
  simp only [ite_true]

theorem average_image (k j : Nat) :
    (matrices k j (fun R => imageSize R) : Rat) =
      ((2^k : Nat) : Rat) * (((2^(k*j) : Nat) : Rat)*lastMap q k j) := by
  rw [← mat_sum,← rs_nat]
  have he : rs (matDomain k j) (fun M => (imageSize M : Rat)) =
      ((2^k : Nat) : Rat) * rs (matDomain k j) (fun M => q (LiftMaps.loss M)) := by
    simp only [image_q,rs,sum_left]
  rw [he,average_all]
  rfl

theorem average_restricted (M : Mat l c) (k : Nat) :
    (matrices k c (fun N => restrictedSize M N) : Rat) =
    (((2^k : Nat) : Rat) * ((2^(k*c) : Nat) : Rat)) * lastMap q k (nullity l c M) := by
  obtain ⟨j,hj,he⟩ := ker_power l c M
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [nullity,he,Nat.log2_two_pow,column_sum M he k (fun x => x),Rat.natCast_mul,average_image,
    Nat.mul_add k j d,Nat.pow_add,Rat.natCast_mul]
  grind

theorem reorder (k l c : Nat) :
    restricted k l c = matrices l c (fun M => matrices k c (fun N => restrictedSize M N)) := by
  simp only [restricted,restrictedSize,sz,← mat_sum,← vec_sum]
  rw [Domain.swap]
  simp only [Domain.swap (vecDomain k) (matDomain l c)]
  rw [Domain.swap]
  rfl

theorem experiment_exact (k l c : Nat) :
    (restricted k l c : Rat) /
        (MatrixHit.vectors k (fun _ => matrices k c (fun _ => matrices l c (fun _ => 1))) : Rat) =
    experiment q k l c := by
  rw [reorder,sample_size,← mat_sum,← rs_nat]
  have hs : rs (matDomain l c) (fun M => (matrices k c (fun N => restrictedSize M N) : Rat)) =
      (((2^k : Nat) : Rat) * ((2^(k*c) : Nat) : Rat)) *
      rs (matDomain l c) (fun M => lastMap q k (nullity l c M)) := by
    simp only [average_restricted,rs,sum_left]
  rw [hs,average_all]
  have hc : (2^k * 2^((l+k)*c) : Nat) = (2^k * 2^(k*c))*2^(l*c) := by
    rw [Nat.add_mul,Nat.pow_add,Nat.mul_comm (2^(l*c)),Nat.mul_assoc]
  have hn : (((2^k * 2^((l+k)*c) : Nat) : Rat)) ≠ 0 := Rat.ne_of_gt
    (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  refine Eq.trans ?_ (Rat.mul_div_cancel hn)
  rw [hc,Rat.natCast_mul,Rat.natCast_mul,experiment]
  grind

theorem trial_q (p : Params) : trial p q = p.F := by
  funext i j u v t
  exact (experiment_exact _ _ _).symm.trans (cell_exact p i j u v t)

end
end Dicyclic.MatrixMean

end
section -- SubgroupLimits

/-!
The convergence criterion and the two growing ranks for actual ordered
pairs of subgroups. No prescribed pattern for the bases, quotient maps
or involutions is needed beyond the stated type of each quotient.
-/
namespace Dicyclic.SubgroupLimits

set_option maxHeartbeats 600000
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.Tails Dicyclic.Variation Dicyclic.MomentLaw Dicyclic.ActualTests

open scoped Classical
noncomputable section

variable {A B : Type} [IntModule A] [IntModule B] {z : A} {n m s : Nat}

def degree (D : Domain A) (E : Domain B) (p : Projection z B) :=
  pairProbability z (combined (inside (allInternal D)) ((presentation E).outside p))

/-- Each value is the exact ordered-pair probability for an actual
group. The groups, squares and quotient maps may vary with the ranks. -/
inductive Realizes (n m : Nat) : Rat → Prop where
  | group {A B : Type} [IntModule A] [IntModule B] {z : A}
      (D : Domain A) (E : Domain B) (p : Projection z B) (h : ExpFour A)
      (hb : OfType B n m) : Realizes n m (degree D E p)

def outer (n m : Nat) := (ActualLaw.law n m).E q

def mean (s m : Nat) := event s m q

def rate (n : Nat) := 14872398004736 * q (n/2)

theorem q_test : KernelLaw.UnitTest q := fun i => ⟨q_nn i,q_one i⟩

theorem Realizes.internal {x : Rat} (h : Realizes n m x) :
    outer n m ≤ x ∧ (2:Rat)^(n/2) * (x-outer n m) ≤ 512 := by
  cases h with
  | group D E p h hb =>
    have k := outside_to_all D E p h hb
    dsimp only at k
    rw [ActualLaw.external_q p hb E] at k
    exact ⟨k.1,k.2.2⟩

theorem Realizes.difference {x : Rat} (h : Realizes n m x) :
    Close x (outer n m) (512*q (n/2)) := by
  have hh := Growth.outside_error h.internal.1 h.internal.2
  unfold Close at *
  grind

theorem Realizes.bound {x : Rat} (h : Realizes n m x) (hn : 2 ≤ n) :
    Within (mean ((n+m)%2) m) x (rate n) := by
  have hx : Within (mean ((n+m)%2) m) (outer n m) (error n) := tv hn m q_test
  have hh := h.difference
  unfold Close at hh
  unfold rate
  unfold error at hx
  exact ⟨fun y hy => by have := hx.1 _ hy;grind,fun y hy => hx.2 y (by grind)⟩

theorem group_estimate (D : Domain A) (E : Domain B) (p : Projection z B) (h : ExpFour A)
    (hb : OfType B n m) (hn : 2 ≤ n) :
    Within (mean ((n+m)%2) m) (degree D E p) (14872398004736*q (n/2)) :=
  (Realizes.group D E p h hb).bound hn

theorem odd_equal (d : Nat) : mean 0 (2*d+1) = mean 1 (2*d+1) := odd_laws d q_test


variable {n m s : Nat} {R : Nat → Nat} {v : Nat → Rat}

/-- A family indexed by every sufficiently large rank. -/
def Sequence (m : Nat) (v : Nat → Rat) := ∀ n, 2 ≤ n → Realizes n m (v n)

theorem along (h : ∀ i, 2 ≤ R i → Realizes (R i) m (v i))
    (hp : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) :
    Regular v ∧ cut v = mean s m := by
  apply same_cut (open_limit _ _)
  intro ε he
  obtain ⟨L,hL⟩ := decay (K:=14872398004736) (by decide +kernel) he
  obtain ⟨N,hN⟩ := hd (L+2)
  refine ⟨N,fun i hi => ?_⟩
  have hhi := hN i hi
  have hx := (h i (by omega)).bound (by omega)
  rw [hp i] at hx
  exact wider hx (Rat.le_of_lt (hL _ (by omega)))

theorem along_groups {A B : Nat → Type} [∀ i, IntModule (A i)] [∀ i, IntModule (B i)]
    {z : ∀ i, A i} (D : ∀ i, Domain (A i)) (E : ∀ i, Domain (B i))
    (p : ∀ i, Projection (z i) (B i)) (h : ∀ i, ExpFour (A i))
    (hb : ∀ i, OfType (B i) (R i) m)
    (hp : ∀ i, (R i+m)%2=s) (hd : MomentDom.Diverges R) :
    Regular (fun i => degree (D i) (E i) (p i)) ∧
    cut (fun i => degree (D i) (E i) (p i)) = mean s m :=
  along (fun i _ => .group _ _ _ (h i) (hb i)) hp hd

theorem Sequence.parity (h : Sequence m v) (hs : s ≤ 1) :
    Regular (fun i => v (ranks s m i)) ∧ cut (fun i => v (ranks s m i)) = mean s m :=
  along (fun _i hi => h _ hi) (ranks_parity hs m) (ranks_diverge _ _)

theorem Sequence.odd_bound (h : Sequence m v) (hm : m%2=1) (hn : 2 ≤ n) :
    Within (mean 0 m) (v n) (rate n) := by
  have h' := (h n hn).bound hn
  have hs : (n+m)%2=0 ∨ (n+m)%2=1 := by omega
  cases hs with
  | inl hx => rwa [hx] at h'
  | inr hx =>
    have he : mean 0 m = mean 1 m := by
      have hh : m = 2*(m/2)+1 := by omega
      exact hh ▸ odd_equal (m/2)
    rwa [he,← hx]

theorem Sequence.odd_limit (h : Sequence m v) (hm : m%2=1) :
    Regular v ∧ cut v = mean 0 m := by
  apply same_cut (open_limit _ _)
  intro ε he
  obtain ⟨L,hL⟩ := decay (K:=14872398004736) (by decide +kernel) he
  exact ⟨L+2,fun i hi => wider (h.odd_bound hm (by omega)) (Rat.le_of_lt (hL i (by omega)))⟩

theorem subsequence {R : Nat → Nat} (hv : Regular v) (hd : MomentDom.Diverges R) :
    cut v = cut (fun i => v (R i)) := by
  apply Together.cut_eq
  intro ε he
  obtain ⟨L,hL⟩ := hv ε he
  obtain ⟨N,hN⟩ := hd L
  exact ⟨N+L,fun i hi => hL i (R i) (by omega) (hN i (by omega))⟩

theorem Sequence.converges (h : Sequence m v) :
    Regular v ↔ mean 0 m = mean 1 m := by
  constructor
  · intro hv
    rw [← (h.parity (by decide : 0 ≤ 1)).2,← (h.parity (by decide : 1 ≤ 1)).2,
      ← subsequence hv (ranks_diverge 0 m),← subsequence hv (ranks_diverge 1 m)]
  · intro he
    apply And.left (b:=cut v = mean 0 m)
    apply same_cut (open_limit _ _)
    intro ε hε
    obtain ⟨L,hL⟩ := decay (K:=14872398004736) (by decide +kernel) hε
    refine ⟨L+2,fun i hi => ?_⟩
    have ht := (h i (by omega)).bound (by omega)
    have eq : mean ((i+m)%2) m = mean 0 m := by
      have h1 : (i+m)%2=0 ∨ (i+m)%2=1 := by omega
      rcases h1 with h1|h1 <;> rw [h1] <;> first | rfl | exact he.symm
    rw [eq] at ht
    exact wider ht (Rat.le_of_lt (hL i (by omega)))


theorem mean_series (s m : Nat) : mean s m = (parameters s m).meanCut := by
  rw [mean,event,MatrixMean.trial_q,original]

theorem exact_even (d : Nat) : mean 0 (2*d) = (even d).meanCut ∧
    mean 1 (2*d) = (odd d).meanCut := by
  have h (s : Nat) (hs : s ≤ 1) : parameters s (2*d) = centered s d hs := by
    unfold parameters centered
    simp only [show s%2 = s by omega,show (2*d)%2 = 0 by omega,show 2*d/2 = d by omega]
  rw [mean_series,mean_series,h 0 (by decide),h 1 (by decide)]
  exact ⟨rfl,rfl⟩

theorem even_gap (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, mean 1 (2*d) y → y < x) ∧ mean 0 (2*d) (x+1/100000) := by
  rw [(exact_even d).1,(exact_even d).2]
  exact all_even verified d

theorem criterion (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {m : Nat} :
    mean 0 m = mean 1 m ↔ m%2=1 := by
  constructor
  · intro he
    by_cases h : m%2=1
    · exact h
    obtain ⟨x,hx,h1⟩ := even_gap verified (m/2)
    rw [show 2*(m/2)=m by omega] at hx h1
    rw [he] at h1
    have := hx _ h1
    grind
  · intro hm
    have h := odd_equal (m/2)
    rwa [show 2*(m/2)+1=m by omega] at h

theorem Sequence.iff_odd (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {m : Nat} {v : Nat → Rat} (h : Sequence m v) : Regular v ↔ m%2=1 :=
  h.converges.trans (criterion verified)

theorem group_criterion (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {A B : Nat → Type} [∀ i, IntModule (A i)] [∀ i, IntModule (B i)]
    {z : ∀ i, A i} {m : Nat} (D : ∀ i, Domain (A i)) (E : ∀ i, Domain (B i))
    (p : ∀ i, Projection (z i) (B i)) (h : ∀ i, ExpFour (A i))
    (hb : ∀ i, OfType (B i) i m) :
    Regular (fun i => degree (D i) (E i) (p i)) ↔ m%2=1 :=
  Sequence.iff_odd verified (fun i _ => .group _ _ _ (h i) (hb i))

def Decimal (s m b : Nat) :=
  mean s m ((b : Rat)/1000000000000) ∧
  ∃ x : Rat, (∀ y, mean s m y → y < x) ∧ x < ((b : Rat)+1)/1000000000000

theorem decimals :
    Decimal 0 0 641282638668 ∧ Decimal 1 0 640855225347 ∧
    Decimal 0 1 644055151948 ∧ Decimal 1 1 644055151948 := by
  simp only [Decimal,mean_series]
  exact all_four

theorem gap_zero :
    ∃ x : Rat, (∀ y, mean 1 0 y → y<x) ∧ mean 0 0 (x+4274/10000000) := by
  obtain ⟨x,hx,hu⟩ := decimals.2.1.2
  refine ⟨x,hx,?_⟩
  have hl := decimals.1.1
  obtain ⟨L,b,hb,hm,he⟩ := hl
  refine ⟨L,b,hb,hm,?_⟩
  have h : x + 4274/10000000 < ((641282638668:Nat):Rat)/1000000000000 := by
    rw [Rat.natCast_ofNat] at hu ⊢;grind
  have := Rat.mul_lt_mul_of_pos_right h hb
  grind


theorem group_experiment (n b : Nat) :
    let p := parameters ((n+b)%2) b
    ∃ g, Variation.m p = b ∧ r p n %2=p.s ∧ Test g ∧ Coupled p n g p.F ∧ outer n b = finiteMean p n g := by
  intro p
  have hp := parity n b
  have he := expectation hp q_test
  rw [mult] at he
  refine ⟨FlagBox.actual p n q,mult _ _,hp,FlagBox.actual_test _ _ q_test,?_,he⟩
  rw [← MatrixMean.trial_q]
  exact FlagBox.actual_coupled hp q_test

theorem outer_rate : Growth.Rate (fun n m => 1-outer n m) := by
  apply Growth.external_rate
  intro n b _
  obtain ⟨g,hm,hs,hg,hc,he⟩ := group_experiment n b
  exact ⟨_,g,hm,hs,hg,hc,by rw [he]⟩

def Family (v : Nat → Nat → Rat) := ∀ n m, 2 ≤ n → Realizes n m (v n m)

theorem Family.rate {v : Nat → Nat → Rat} (h : Family v) :
    Growth.Rate (fun n m => 1-v n m) := by
  apply Growth.all_rate
  intro n b hn
  obtain ⟨g,hm,hs,hg,hc,he⟩ := group_experiment n b
  have hh := (h n b hn).internal
  rw [he] at hh
  exact ⟨_,g,hm,hs,hg,hc,hh⟩

theorem Family.factorization {v : Nat → Nat → Rat} (h : Family v) :
    ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
      Close (1-v n m) (Growth.center (n%2) L * Growth.center ((n+m)%2) L)
        (K*(q (n/2)+q (m/2))) := Growth.rate_formula h.rate

def Three (w : Nat → Nat → Rat) :=
  (∀ v, Regular v → (Growth.Cluster w v ↔ ∃ j, j ≤ 2 ∧ Together v (Growth.code j))) ∧
  (∀ j, j ≤ 2 → Regular (Growth.code j) ∧ Growth.Cluster w (Growth.code j)) ∧
  (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Together (Growth.code i) (Growth.code j)) ∧
  (∀ L, Growth.code 1 L * Growth.code 1 L = Growth.code 0 L * Growth.code 2 L)

theorem Family.clusters (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {v : Nat → Nat → Rat} (h : Family v) : Three (fun n m => 1-v n m) :=
  Growth.exactly_three verified h.rate

theorem exterior_clusters (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) :
    Three (fun n m => 1-outer n m) := Growth.exactly_three verified outer_rate

theorem both_grow (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {A B : Nat → Nat → Type} [∀ n m, IntModule (A n m)] [∀ n m, IntModule (B n m)]
    {z : ∀ n m, A n m} (D : ∀ n m, Domain (A n m)) (E : ∀ n m, Domain (B n m))
    (p : ∀ n m, Projection (z n m) (B n m)) (h : ∀ n m, ExpFour (A n m))
    (hb : ∀ n m, OfType (B n m) n m) :
    let v := fun n m => degree (D n m) (E n m) (p n m)
    (∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
      Close (1-v n m) (Growth.center (n%2) L * Growth.center ((n+m)%2) L)
        (K*(q (n/2)+q (m/2)))) ∧ Three (fun n m => 1-v n m) := by
  intro v
  have hf : Family v := fun n m _ => .group _ _ _ (h n m) (hb n m)
  exact ⟨hf.factorization,hf.clusters verified⟩

end

end Dicyclic.SubgroupLimits

end
section -- SpecialCases

/-!
The three model families. In the nonzero free case a pivot shear
works for every involution, independently at each rank. All projections
and exponent assertions are supplied explicitly.
-/
namespace Dicyclic.SpecialCases

set_option maxHeartbeats 600000
set_option Elab.async false
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.OrderTypes Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.Cover Dicyclic.SubgroupLimits Dicyclic.Tails Dicyclic.ActualTests Dicyclic.Variation Dicyclic.MomentLaw

variable {n m : Nat}

theorem coords_type (n m : Nat) : OfType (Coordinates n m) n m :=
  ⟨id,fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ _ => rfl⟩

theorem free_type (n : Nat) : OfType (Free n) n 0 := by
  refine ⟨Prod.fst,?_,fun x => ⟨(x,0),rfl⟩,fun _ _ => rfl⟩
  intro a b h
  exact Prod.ext h (funext fun i => Fin.elim0 i)

theorem free_exp (n : Nat) : ExpFour (Free n) := exp_four_iff.mpr free_four

theorem short_exp (n : Nat) : ExpFour (Free n × Fin 2) := by
  apply exp_four_iff.mpr
  intro x
  exact Prod.ext (free_four x.1) ((by decide : ∀ a : Fin 2, a+a+(a+a)=0) x.2)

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

def swap (i j : Fin (n+1)) : Fin (n+1) :=
  if j = i then 0 else if j=0 then i else j

theorem swap_zero (i : Fin (n+1)) : swap i 0 = i := by
  unfold swap;grind

theorem swap_swap (i j : Fin (n+1)) : swap i (swap i j) = j := by
  unfold swap;grind

theorem pivot {z : Free (n+1)} (hz : z+z=0) (hn : z ≠ 0) :
    ∃ i, z i = 2 := by
  apply Classical.byContradiction
  intro he
  apply hn
  funext i
  have h : z i + z i = 0 := congrFun hz i
  exact (by decide : ∀ a : Fin 4, a+a=0 → a ≠ 2 → a=0) _ h (fun e => he ⟨i,e⟩)


variable {n : Nat}

/-- Extract the pivot and shear all other nonzero coordinates with it. -/
def removed (z : Free (n+1)) (i : Fin (n+1)) (x : Free (n+1)) : Free n :=
  fun j => x (swap i j.succ) - if z (swap i j.succ) = 0 then 0 else x i

def quotientMap (z : Free (n+1)) (i : Fin (n+1)) (x : Free (n+1)) : Coordinates n 1 :=
  (removed z i x, fun _ => residue (x i))

theorem quotient_add (z : Free (n+1)) (i : Fin (n+1)) (x y : Free (n+1)) :
    quotientMap z i (x+y) = quotientMap z i x + quotientMap z i y := by
  apply Prod.ext
  · funext j
    change (x (swap i j.succ) + y (swap i j.succ)) -
      (if z (swap i j.succ)=0 then 0 else x i + y i) =
      (x (swap i j.succ) - (if z (swap i j.succ)=0 then 0 else x i)) +
      (y (swap i j.succ) - (if z (swap i j.succ)=0 then 0 else y i))
    split <;> grind
  · funext _
    exact (by decide : ∀ a b : Fin 4, residue (a+b) = residue a + residue b) (x i) (y i)

theorem quotient_surj (z : Free (n+1)) (i : Fin (n+1)) :
    Function.Surjective (quotientMap z i) := by
  rintro ⟨y,w⟩
  let h := Fin.ofNat 4 (w 0).val
  let u (j : Fin n) := y j + if z (swap i j.succ)=0 then 0 else h
  let x (j : Fin (n+1)) := consFin (h,u) (swap i j)
  have he : x i = h := by unfold x swap;rw [ite_eq_left rfl];rfl
  have hx (j : Fin n) : x (swap i j.succ) = u j := by
    unfold x
    rw [swap_swap]
    simp [consFin]
  refine ⟨x,Prod.ext ?_ ?_⟩
  · funext j
    change x (swap i j.succ) - (if z (swap i j.succ)=0 then 0 else x i) = y j
    rw [hx,he,show u j = y j + (if z (swap i j.succ)=0 then 0 else h) from rfl]
    grind
  · funext j
    change residue (x i) = w j
    rw [he,show j=0 by omega]
    exact (by decide : ∀ b : Fin 2, residue (Fin.ofNat 4 b.val)=b) (w 0)

theorem extensional {x y : Free (n+1)} (i : Fin (n+1)) (h : x i=y i)
    (h' : ∀ j : Fin n, x (swap i j.succ) = y (swap i j.succ)) : x=y := by
  funext k
  have he (j : Fin (n+1)) : x (swap i j) = y (swap i j) := by
    induction j using Fin.cases with
    | zero => rw [swap_zero,h]
    | succ j => exact h' j
  have := he (swap i k)
  rwa [swap_swap] at this


variable {n : Nat} {z : Free (n+1)}

theorem quotient_kernel (hz : z+z=0) {i : Fin (n+1)} (hi : z i=2) (x : Free (n+1)) :
    quotientMap z i x = 0 ↔ squareSpan z x := by
  have he (j : Fin n) : z (swap i j.succ) = 0 ∨ z (swap i j.succ) = 2 :=
    (by decide : ∀ a : Fin 4, a+a=0 → a=0 ∨ a=2) _ (congrFun hz (swap i j.succ))
  constructor
  · intro h
    have hr : residue (x i)=0 := congrFun (congrArg Prod.snd h) 0
    have hu (j : Fin n) : x (swap i j.succ) =
        if z (swap i j.succ)=0 then 0 else x i :=
      AddCommGroup.sub_eq_zero_iff.mp (congrFun (congrArg Prod.fst h) j)
    have hb : x i = 0 ∨ x i = 2 :=
      (by decide : ∀ a : Fin 4, residue a = 0 → a=0 ∨ a=2) _ hr
    rcases hb with h0|h2
    · left
      exact extensional i h0 (fun j => by rw [hu,h0];split <;> rfl)
    · right
      apply extensional i (h2.trans hi.symm)
      intro j
      rw [hu,h2]
      cases he j with
      | inl e => rw [e,ite_eq_left rfl]
      | inr e => rw [e,ite_eq_right (by decide)]
  · intro hx
    rcases hx with hx|hx <;> subst x
    · apply Prod.ext
      · funext j
        change (0:Fin 4) - (if z (swap i j.succ)=0 then 0 else 0) = 0
        split <;> decide +kernel
      · funext _;rfl
    · apply Prod.ext
      · funext j
        change z (swap i j.succ) - (if z (swap i j.succ)=0 then 0 else z i) = 0
        apply AddCommGroup.sub_eq_zero_iff.mpr
        rw [hi]
        cases he j with
        | inl e => rw [e,ite_eq_left rfl]
        | inr e => rw [e,ite_eq_right (by decide)]
      · funext _
        change residue (z i)=0
        rw [hi];rfl

noncomputable def longProjection (hz : z+z=0) (hn : z ≠ 0) :
    Projection z (Coordinates n 1) where
  map := quotientMap z (Classical.choose (pivot hz hn))
  surj := quotient_surj _ _
  plus := quotient_add _ _
  kernel := quotient_kernel hz (Classical.choose_spec (pivot hz hn))


noncomputable section

def shortDomain (n : Nat) := prodDomain (freeDomain n) (finDom 2)

def quotientDomain (n : Nat) := prodDomain (freeDomain n) (vectors (finDom 2) 1)

def zeroDegree (n : Nat) :=
  SubgroupLimits.degree (freeDomain n) (freeDomain n) (trivialProjection n)

def shortDegree (n : Nat) :=
  SubgroupLimits.degree (shortDomain n) (freeDomain n) (shortProjection n)

def longDegree (n : Nat) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) :=
  SubgroupLimits.degree (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)

theorem zero_sequence : Sequence 0 zeroDegree :=
  fun n _ => .group _ _ _ (free_exp n) (free_type n)

theorem short_sequence : Sequence 0 shortDegree :=
  fun n _ => .group _ _ _ (short_exp n) (free_type n)

theorem long_sequence (z : ∀ n, Free (n+1)) (hz : ∀ n, z n + z n=0) (hn : ∀ n, z n ≠ 0) :
    Sequence 1 (fun n => longDegree n (z n) (hz n) (hn n)) :=
  fun n _ => .group _ _ _ (free_exp (n+1)) (coords_type n 1)

/-- The three displayed rows of the introductory example, with
arbitrary nonzero square on n+1 free factors in the middle row. -/
theorem three_rows (n : Nat) (hr : 2 ≤ n) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) :
    Within (mean (n%2) 0) (zeroDegree n) (rate n) ∧
    Within (mean 0 1) (longDegree n z hz hn) (rate n) ∧
    Within (mean (n%2) 0) (shortDegree n) (rate n) := by
  refine ⟨(zero_sequence _ hr).bound hr,?_,(short_sequence _ hr).bound hr⟩
  have he := group_estimate (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)
    (free_exp (n+1)) (coords_type n 1) hr
  have hp : (n+1)%2=0 ∨ (n+1)%2=1 := by omega
  rcases hp with h|h
  · rw [h] at he; exact he
  · rw [h,← show mean 0 1 = mean 1 1 from odd_equal 0] at he; exact he

theorem long_limit (z : ∀ n, Free (n+1)) (hz : ∀ n, z n + z n=0) (hn : ∀ n, z n ≠ 0) :
    Regular (fun n => longDegree n (z n) (hz n) (hn n)) ∧
    cut (fun n => longDegree n (z n) (hz n) (hn n)) = mean 0 1 :=
  (long_sequence z hz hn).odd_limit (by decide)

theorem rows_separate :
    ∃ x : Rat, ∀ v : Nat → Rat, v=zeroDegree ∨ v=shortDegree →
      (∀ y, cut (fun i => v (ranks 1 0 i)) y → y<x) ∧
        cut (fun i => v (ranks 0 0 i)) (x+4274/10000000) := by
  obtain ⟨x,hu,hl⟩ := gap_zero
  refine ⟨x,fun v hv => ?_⟩
  have h : Sequence 0 v := by rcases hv with rfl|rfl; exact zero_sequence; exact short_sequence
  rw [(h.parity (by decide : 0 ≤ 1)).2,(h.parity (by decide : 1 ≤ 1)).2]
  exact ⟨hu,hl⟩


open scoped Classical

theorem same_rank (n : Nat) (hr : 2 ≤ n) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) :
    Within (mean ((n+1)%2) 0) (zeroDegree (n+1)) (rate (n+1)) ∧
    Within (mean 0 1) (longDegree n z hz hn) (2*rate (n+1)) ∧
    Within (mean ((n+1)%2) 0) (shortDegree (n+1)) (rate (n+1)) := by
  have hh : 2 ≤ n+1 := by omega
  refine ⟨(zero_sequence _ hh).bound hh,?_,(short_sequence _ hh).bound hh⟩
  apply wider (three_rows n hr z hz hn).2.1
  have he := q_mono (by omega : (n+1)/2 ≤ n/2+1)
  rw [q_step] at he
  unfold rate
  grind

theorem cyclic_rows (n : Nat) (z : Free (n+1)) (hz : z+z=0) (hn : z ≠ 0) :
    let a := CyclicLimits.degree (freeDomain n) (freeDomain n) (trivialProjection n)
    let b := CyclicLimits.degree (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)
    let c := CyclicLimits.degree (shortDomain n) (freeDomain n) (shortProjection n)
    (5/9 ≤ a ∧ (2:Rat)^n*(a-5/9) ≤ 2) ∧
    (3/4 ≤ b ∧ (2:Rat)^n*(b-3/4) ≤ 2) ∧
    (3/4 ≤ c ∧ (2:Rat)^n*(c-3/4) ≤ 2) := by
  have h1 := uniform_bound (freeDomain n) (freeDomain n) (trivialProjection n)
    (AddCommMonoid.zero_add _) (free_exp n) (free_type n)
  have h2 := uniform_bound (freeDomain (n+1)) (quotientDomain n) (longProjection hz hn)
    hz (free_exp (n+1)) (coords_type n 1)
  have h3 := uniform_bound (shortDomain n) (freeDomain n) (shortProjection n)
    (Prod.ext (AddCommMonoid.zero_add _) (by decide : (1:Fin 2)+1=0)) (short_exp n) (free_type n)
  rw [CyclicLimits.target,ite_eq_left rfl] at h1
  rw [CyclicLimits.target,ite_eq_right hn] at h2
  rw [CyclicLimits.target,ite_eq_right (fun h =>
    (by decide : (1:Fin 2)≠0) (congrArg Prod.snd h))] at h3
  exact ⟨h1,h2,h3⟩

end

end Dicyclic.SpecialCases

end
section -- MultiplicityCases

/-!
Short and long square positions in a general exponent-four base.
Both signs of the multiplicity change follow by giving explicit quotient
projections. A family at all ranks witnesses the cluster and convergence
criteria for concrete groups.
-/
namespace Dicyclic.MultiplicityCases

set_option maxHeartbeats 600000
set_option Elab.async false
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.Types Dicyclic.OrderTypes Dicyclic.CyclicLimits Dicyclic.InternalBounds Dicyclic.SubgroupLimits Dicyclic.SpecialCases Dicyclic.Tails Dicyclic.MomentLaw

variable {n d : Nat}

noncomputable def coordsDomain (n d : Nat) := prodDomain (vectors (finDom 4) n) (vectors (finDom 2) d)

theorem coords_exp (n d : Nat) : ExpFour (Coordinates n d) := by
  apply exp_four_iff.mpr
  intro x
  refine Prod.ext (Cover.free_four x.1) ?_
  funext i
  exact (by decide : ∀ a : Fin 2, a+a+(a+a)=0) (x.2 i)

def zeroProjection (n d : Nat) : Projection (0 : Coordinates n d) (Coordinates n d) where
  map := id
  surj x := ⟨x,rfl⟩
  plus _ _ := rfl
  kernel _ := ⟨fun a => .inl a, fun a => a.elim id id⟩

def extract (i : Fin (d+1)) (x : Coordinates n (d+1)) : Fin 2 × Coordinates n d :=
  (x.2 i,x.1,fun j => x.2 (SpecialCases.swap i j.succ))

theorem extract_inj (i : Fin (d+1)) : Function.Injective (extract (n:=n) i) := by
  intro x y h
  have h0 : x.2 i = y.2 i := congrArg Prod.fst h
  have h1 : x.1 = y.1 := congrArg (fun z => z.2.1) h
  have h2 : ∀ j : Fin d, x.2 (SpecialCases.swap i j.succ) = y.2 (SpecialCases.swap i j.succ) :=
    fun j => congrFun (congrArg Prod.snd (congrArg Prod.snd h)) j
  refine Prod.ext h1 ?_
  funext k
  have he (j : Fin (d+1)) : x.2 (SpecialCases.swap i j) = y.2 (SpecialCases.swap i j) := by
    induction j using Fin.cases with
    | zero => rw [swap_zero,h0]
    | succ j => exact h2 j
  have := he (SpecialCases.swap i k)
  rwa [swap_swap] at this

theorem extract_surj (i : Fin (d+1)) : Function.Surjective (extract (n:=n) i) := by
  rintro ⟨b,x,y⟩
  let u (j : Fin (d+1)) := consFin (b,y) (SpecialCases.swap i j)
  refine ⟨(x,u),Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · change u i=b
    unfold u SpecialCases.swap
    rw [ite_eq_left rfl];rfl
  · funext j
    change u (SpecialCases.swap i j.succ) = y j
    unfold u
    rw [swap_swap]
    simp [consFin]

theorem extract_zero (i : Fin (d+1)) : extract i (0:Coordinates n (d+1)) = 0 := rfl

theorem extract_plus (i : Fin (d+1)) (x y : Coordinates n (d+1)) :
    extract i (x+y) = extract i x + extract i y := rfl


variable {n d : Nat}

theorem short_case {z : Coordinates n (d+1)} (hz : z+z=0) (hn : z.2 ≠ 0) :
    Nonempty (Projection z (Coordinates n d)) := by
  have hp : ∃ i, z.2 i = 1 := by
    apply Classical.byContradiction
    intro hm
    apply hn
    funext i
    exact (by decide : ∀ a : Fin 2, a ≠ 1 → a=0) _ (fun e => hm ⟨i,e⟩)
  obtain ⟨i,hi⟩ := hp
  let w := (extract i z).2
  have hw : w+w=0 := by
    have e := congrArg (extract i) hz
    rw [extract_plus,extract_zero] at e
    exact congrArg Prod.snd e
  let p := TwoFactors.short w hw
  refine ⟨⟨fun x => p.map (extract i x),?_,?_,?_⟩⟩
  · intro b
    obtain ⟨y,hy⟩ := p.surj b
    obtain ⟨x,hx⟩ := extract_surj i y
    exact ⟨x,by rw [hx,hy]⟩
  · intro x y
    rw [extract_plus,p.plus]
  · intro x
    have he : (1,w) = extract i z := Prod.ext hi.symm rfl
    rw [p.kernel,squareSpan,squareSpan,he,← extract_zero i]
    exact ⟨fun h => Or.imp (fun e => extract_inj _ e) (fun e => extract_inj _ e) h,
      fun h => Or.imp (congrArg _) (congrArg _) h⟩

def merge (x : Coordinates n 1) (v : Fin d → Fin 2) : Coordinates n (d+1) :=
  (x.1,consFin (x.2 0,v))

theorem merge_zero (x : Coordinates n 1) (v : Fin d → Fin 2) :
    merge x v = 0 ↔ x=0 ∧ v=0 := by
  constructor
  · intro h
    have h1 : x.1=0 := congrArg Prod.fst h
    have h2 : consFin (x.2 0,v) = consFin ((0:Fin 2),(0:Fin d → Fin 2)) := by
      refine (congrArg Prod.snd h).trans ?_
      funext i
      cases i using Fin.cases <;> simp [consFin] <;> rfl
    have he := cons_inj h2
    refine ⟨Prod.ext h1 ?_,congrArg Prod.snd he⟩
    funext i
    rw [show i=0 by omega]
    exact congrArg Prod.fst he
  · rintro ⟨rfl,rfl⟩
    refine Prod.ext rfl ?_
    funext i
    change consFin ((0:Fin 2),(0:Fin d → Fin 2)) i = 0
    cases i using Fin.cases <;> simp [consFin] <;> rfl

theorem long_case {z : Coordinates (n+1) d} (hz : z+z=0) (hn : z.1 ≠ 0) (h0 : z.2=0) :
    Nonempty (Projection z (Coordinates n (d+1))) := by
  let p := longProjection (show z.1+z.1=0 from congrArg Prod.fst hz) hn
  refine ⟨⟨fun x => merge (p.map x.1) x.2,?_,?_,?_⟩⟩
  · rintro ⟨x,y⟩
    obtain ⟨⟨b,v⟩,e⟩ := cons_surj y
    obtain ⟨u,hu⟩ := p.surj (x,fun _ => b)
    refine ⟨(u,v),?_⟩
    change merge (p.map u) v = (x,y)
    rw [hu]
    exact Prod.ext rfl e
  · intro x y
    change merge (p.map (x.1+y.1)) (x.2+y.2) =
      merge (p.map x.1) x.2 + merge (p.map y.1) y.2
    rw [p.plus]
    exact Prod.ext rfl (cons_add ((p.map x.1).2 0,x.2) ((p.map y.1).2 0,y.2))
  · intro x
    rw [merge_zero,p.kernel,squareSpan,squareSpan]
    constructor
    · rintro ⟨h,h'⟩
      exact h.elim (fun e => .inl (Prod.ext e h')) (fun e => .inr (Prod.ext e (h'.trans h0.symm)))
    · rintro (h|h)
      · rw [h];exact ⟨.inl rfl,rfl⟩
      · rw [h];exact ⟨.inr rfl,h0⟩


variable {A B : Type} [IntModule A] [IntModule B] {n d : Nat}

theorem transfer {z : A} (p : Projection z B) (q : Projection z (Coordinates n d)) :
    OfType B n d := by
  let g (x : Coordinates n d) := Classical.choose (q.surj x)
  have right (x : Coordinates n d) : q.map (g x) = x := Classical.choose_spec (q.surj x)
  have same (x y : A) : p.map x = p.map y ↔ q.map x = q.map y := by
    have h (s : Projection z B) : s.map x = s.map y ↔ squareSpan z (x-y) := by
      rw [← AddCommGroup.sub_eq_zero_iff,← s.map_minus,s.kernel]
    rw [h p,← AddCommGroup.sub_eq_zero_iff,← q.map_minus,q.kernel]
  refine ⟨fun x => p.map (g x),?_,?_,?_⟩
  · intro x y h
    have hh := (same (g x) (g y)).mp h
    rwa [right,right] at hh
  · intro b
    obtain ⟨x,hx⟩ := p.surj b
    exact ⟨q.map x,((same _ _).mpr (right _)).trans hx⟩
  · intro x y
    rw [← p.plus,same,right,q.plus,right,right]

/-- A nonzero square changes the number of short factors by exactly
one. The sign is determined by its short coordinate. -/
theorem classification {z : Coordinates n d} (p : Projection z B)
    (hz : z+z=0) (hn : z ≠ 0) :
    (z.2 ≠ 0 → 0 < d ∧ OfType B n (d-1)) ∧
    (z.2 = 0 → 0 < n ∧ OfType B (n-1) (d+1)) := by
  constructor
  · intro hs
    cases d with
    | zero => exact False.elim (hs (funext fun j => Fin.elim0 j))
    | succ d =>
      obtain ⟨q⟩ := short_case hz hs
      exact ⟨Nat.zero_lt_succ _,transfer p q⟩
  · intro hs
    have h : z.1 ≠ 0 := fun he => hn (Prod.ext he hs)
    cases n with
    | zero => exact False.elim (h (funext fun j => Fin.elim0 j))
    | succ n =>
      obtain ⟨q⟩ := long_case hz h hs
      exact ⟨Nat.zero_lt_succ _,transfer p q⟩

theorem zero_type (p : Projection (0:Coordinates n d) B) : OfType B n d :=
  transfer p (zeroProjection n d)

noncomputable def modelDegree (n m : Nat) :=
  SubgroupLimits.degree (coordsDomain n m) (coordsDomain n m) (zeroProjection n m)

theorem model_family : SubgroupLimits.Family modelDegree :=
  fun n m _ => .group _ _ _ (coords_exp n m) (coords_type n m)

theorem all_three (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) :
    Three (fun n m => 1-modelDegree n m) := model_family.clusters verified

theorem all_parities (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (m : Nat) :
    Regular (fun n => modelDegree n m) ↔ m%2 = 1 :=
  Sequence.iff_odd verified (fun _ hn => model_family _ _ hn)


/-- Coordinate-free input. Choosing any isomorphism for the base
produces exactly the same two alternatives for the quotient. -/
theorem multiplicities {A B : Type} [IntModule A] [IntModule B] {z : A} {n d : Nat}
    (p : Projection z B) (ha : OfType A n d) (hz : z+z=0) (hn : z ≠ 0) :
    (0 < d ∧ OfType B n (d-1)) ∨ (0 < n ∧ OfType B (n-1) (d+1)) := by
  obtain ⟨f,inj,sur,add⟩ := ha
  obtain ⟨u,hu⟩ := sur z
  have h0 : f 0 = 0 := by
    have h := add 0 0
    rw [AddCommMonoid.zero_add] at h
    grind
  have hu2 : u+u=0 := inj (by rw [add,hu,hz,h0])
  have hne : u≠0 := fun h => hn (by rw [← hu,h,h0])
  let q : Projection u B := {
    map := fun x => p.map (f x)
    surj := fun y => by
      obtain ⟨a,ha⟩ := p.surj y
      obtain ⟨x,hx⟩ := sur a
      exact ⟨x,by rw [hx,ha]⟩
    plus := fun x y => by rw [add,p.plus]
    kernel := fun x => by
      rw [p.kernel,squareSpan,squareSpan]
      exact ⟨fun h => h.elim (fun e => .inl (inj (e.trans h0.symm)))
        (fun e => .inr (inj (e.trans hu.symm))),
        fun h => h.elim (fun e => .inl ((congrArg f e).trans h0))
        (fun e => .inr ((congrArg f e).trans hu))⟩ }
  have h := classification q hu2 hne
  exact (Classical.em (u.2=0)).elim (fun e => .inr (h.2 e)) (fun e => .inl (h.1 e))


end Dicyclic.MultiplicityCases

end
