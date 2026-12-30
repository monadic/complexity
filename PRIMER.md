# Intuition First: A Step-by-Step Primer on Possible-Worlds Computing, Catalytic Memory, and Non-Abelian Holonomy

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra, and Claude Fable  
**Audience:** Software engineers, mathematicians, complexity theorists, and AI research agents who want the core ideas in plain English before opening a formal proof.  
**Prerequisites:** None beyond comfort with binary strings, XOR, and basic probability. Every concept starts from a tiny example you can trace by hand.

---

## Why This Primer Exists

When a computer solves a problem, what actually forces it to spend time and memory?

This primer introduces the main constructions behind our **21 standalone papers** and **19 Pure Lean 4.37.1 formalization modules** (`49,155` lines of code, `1,959` theorems and lemmas, and `129` flagship `#print axioms` theorems) using concrete toy examples before formal notation. The program investigates two linked questions in complexity theory:
1. **How far can catalytic memory compress time into space?** Building on catalytic computation (Buhrman, Cleve, Koucký, Loff, and Speelman 2014; Cook and Mertz 2024) and Williams's $O(\sqrt{T\log T})$ simulation (2025), borrowing pre-filled ("dirty") memory and restoring every bit on exit pushes non-oblivious single-work-tape Turing machines, $K_h$-minor-free circuits, bounded-reversal multi-tape machines, and cached Bit-RAMs strictly below $\sqrt{T}$ space.
2. **What separates computational cost when marginal statistics match?** Two summaries can share the exact same Shannon entropy, conditional mutual information, and single-side marginals while differing exponentially in remaining communication cost; two pointer games can share identical distributions over execution paths and verdicts while differing polynomially in query work. Tracking fibers across the universe $\Omega$ of possible inputs using 4-cycle holonomy, non-abelian $A_5$ actions, and linear-logic resource grades isolates the exact structural invariants behind those gaps.

The core tools fall into three recurring themes:
- **Possible-Worlds Computing:** viewing computation not as a single run on one input, but as partitioning a universe $\Omega$ of possible inputs into consistent fibers.
- **Catalytic Memory and Williams Boards:** borrowing pre-filled memory, compressing Turing machine executions below $\sqrt{T}$ space, and restoring every single bit on exit.
- **Non-Abelian Holonomy and Linear-Logic Coupling:** distinguishing equal-entropy summaries via 4-cycle curvature and simple-group actions, separating single-tape ribbons from freely reversing multi-tape wiring harnesses, and typing upper bounds as reversible catalytic morphisms while lower bounds inhabit empty solver types.

Part I climbs the 5-step conceptual ladder from a single 8-bit input string to Williams's spacetime boards. Part II explains the six core technical primitives using concrete software analogies and toy examples. Part III gives a 4-track reading map into all 21 papers and 19 Lean 4 modules.

---

## Part I: The 5-Step Conceptual Ladder (Starting From Zero)

### Step 1: What Is a *Book*? (A Concrete Input Instance)

A **book** is simply a read-only input file of $n$ bits (or letters) sitting on disk before the program starts.

Think of an 8-letter toy book $B \in \{0, 1\}^8$:

```text
Index:     0   1   2   3   4   5   6   7
         +---+---+---+---+---+---+---+---+
Book B:  | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 0 |
         +---+---+---+---+---+---+---+---+
                   ^
             read-only cursor
```

Nothing changes inside the book while the algorithm runs. You may inspect letters one by one, compute parities across regions, or scan the book in multiple passes, but the book itself is fixed. We use the word *book* instead of *input string* because the next step organizes those letters into structured pages.

---

### Step 2: What Is a *2D $X \times Y$ Book*? (Pages, Tables, and Two-Party Records)

Real programs rarely treat an input as an unstructured blob of bits. They parse it into **rows and columns** (records and fields, pages and letters, or two separate files held by two readers).

A **2D $X \times Y$ book** organizes the same $n$ bits into a rectangular layout. Two views appear throughout our papers:

1. **A Page-and-Field Table (Pointer Book):** $P$ pages (rows) $\times$ several structured fields (columns). Here is a tiny $4 \times 4$ book with 4 pages, where each page holds a 1-bit heading $a_i$, a 2-bit pointer $w_i$ to another page, and a 1-bit rare correction flag $e_i$:

```text
         Heading   Pointer (2 bits)   Correction
           a_i       w_i (next page)     e_i
        +---------+------------------+------------+
Page 0  |    1    |    10  (-> P2)   |     0      |
Page 1  |    0    |    11  (-> P3)   |     0      |
Page 2  |    0    |    01  (-> P1)   |     1      |
Page 3  |    1    |    00  (-> P0)   |     0      |
        +---------+------------------+------------+
```

2. **A Two-Page Product Book ($\mathcal{X} \times \mathcal{Y}$):** Split the book into a left page $x \in \mathcal{X}$ (held by Alice) and a right page $y \in \mathcal{Y}$ (held by Bob). Now the entire set of books forms a 2D grid whose rows are all possible left pages $x$ and whose columns are all possible right pages $y$. Any communication protocol or summary splits this 2D grid into sub-tables (rectangles or bipartite graphs).

---

### Step 3: What Is a *Game on a Book*? (The Spelling Bee)

A **game on a book** (which we call a **spelling bee**) turns a book into a decision problem with an explicit resource budget:

- **Setup:** Nature draws a secret book $B$ from a known probability distribution (usually independent fair coin flips, or fair headings with rare corrections).
- **The Verdict:** A rule $Y(B) \in \{0, 1\}$ (or $\{-1, +1\}$) defines the single winning bit for book $B$.
- **The Judge:** A tiny-memory judge can verify $Y(B)$ easily by following the rule directly (for example, following a few pointers in $O(\log n)$ memory).
- **The Player (Algorithm):** The player wants to announce $Y(B)$ while staying inside a tight resource cap: a hard query deadline, a bounded number of feedback rounds, a small public summary, or limited working memory.

#### Concrete 3-Step Toy Playthrough

Take the $4 \times 4$ pointer book from Step 2, with rule: *"Start at Page 0, follow one pointer to reach target page $J$, and output $Y(B) = a_J \oplus e_J$."*

```text
Step 1: Player reads Page 0 pointer  -->  w_0 = 10  (target page is J = 2)
Step 2: Player jumps to Page 2       -->  reads a_2 = 0 and correction e_2 = 1
Step 3: Player computes verdict      -->  Y(B) = 0 XOR 1 = 1  (Winner announced!)
```

Now tighten the rules! Suppose the player is only allowed **2 bit-probes** (a hard deadline), or must commit to a guess before reading the rare correction $e_2$ (which is `1` only $1\%$ of the time). Reading `w_0` alone already uses 2 bits; reading `a_2` gets the answer right $99\%$ of the time, while achieving **100% certainty** forces reading `e_2` as well. Papers 1, 2, 3, and 4 study exact cliffs between 99% accuracy and 100% certainty under these deadlines.

---

### Step 4: From *One Book* to *Many Books* and the Universe $\Omega$ of Possible Worlds

Here is the first conceptual leap of the entire framework: **watching a single run on one book cannot explain why computation costs work.**

On our single toy book from Step 3, the trivial one-line program `return 1` reads zero bits, takes zero memory, and outputs the right winner. Why is `return 1` not a valid solver? Because it fails on *other* books the machine might have been given.

To measure real computational work, we track the **universe of possible worlds** $\Omega = \{0, 1\}^n$ (the set of all $2^n$ books consistent with the prior) and watch how the set of **still-consistent worlds** $S_t \subseteq \Omega$ shrinks as the algorithm makes observations:

- Before reading anything: $S_0 = \Omega$.
- After each observation $z_t$: the surviving set splits into disjoint subsets (**fibers**) according to the answer observed.
- Stopping rule for certainty: the player can safely output `1` only when every surviving book in $S_t$ has $Y(B) = 1$ (a **monochromatic fiber**).

#### Concrete 16-World $\Omega$ Splitting Walkthrough

Let $\Omega = \{0, 1\}^4$ be all 16 possible 4-bit books $(b_0, b_1, b_2, b_3)$, with verdict:
- if $b_0 = 0$, output $Y = b_1 \oplus b_2$;
- if $b_0 = 1$, output $Y = b_2 \oplus b_3$.

Watch how a player's queries carve $\Omega$ from `16 -> 8 -> 4 -> 2 -> 1` worlds:

```text
Level 0:  All 16 worlds in Omega (8 with Y=1, 8 with Y=0)
          |
          +-- query b_0 = 1 -->  8 worlds survive: (1, *, *, *)  [4 win, 4 lose]
                                 |
                                 +-- query b_2 = 0 -->  4 worlds survive: (1, *, 0, *)  [2 win, 2 lose]
                                                        |
                                                        +-- query b_3 = 1 -->  2 worlds survive:
                                                                               (1, 0, 0, 1) -> Y = 1
                                                                               (1, 1, 0, 1) -> Y = 1
                                                                               [MONOCHROMATIC! STOP & OUTPUT 1]
                                                                               |
                                                                               +-- (optional) query b_1 = 0 --> 1 world
```

Notice two things right away:
1. **You do not need to reach 1 world.** Stopping at a 2-world monochromatic fiber lets the player skip reading $b_1$ completely.
2. **Fiber size is not everything.** Two different queries can both cut 16 worlds down to 8 worlds (identical 1-bit entropy drop), yet one query (`b_0`) aligns with the structure of $Y$ while another (`b_1 XOR b_3`) leaves the surviving worlds tangled. In geometry, tracking how observations slice $\Omega$ into fibers turns an algorithm into a **fibered space (or sheaf) of worlds**.

---

### Step 5: Direct Bridge to Turing Machines and Williams's $X \times Y$ Spacetime Pages/Boards

How does a spelling book connect directly to real Turing machines and deterministic space compression?

When a deterministic Turing machine runs for $T$ steps on an input book $x$, its complete execution traces a **2D spacetime grid**:
- The horizontal axis $X$ is **tape position** (memory cells).
- The vertical axis $t$ is **time** ($0, 1, \dots, T$).

Following Michael Paterson's spatial tiling (1972) and Ryan Williams's 2025 breakthrough simulating time-$T$ multitape Turing machines in $O(\sqrt{T\log T})$ deterministic space (powered by James Cook and Ian Mertz's 2024 catalytic tree evaluation), we tile this $X \times T$ spacetime grid into local rectangular **pages** (which we call **Williams boards**) of tape width $a$ and time height $b$:

```text
Time t
  ^     +----------------+----------------+----------------+
  |     |  top tape out  |  top tape out  |  top tape out  |
  |     |   Tile (e, 0)  |  Tile (e, 1)   |  Tile (e, 2)   |
  |     |   (width a)  ==+=> head seam ==+=>  (width a)    |
  |     |  bot tape in   |  bot tape in   |  bot tape in   |
  +-----+----------------+----------------+----------------+
  |     |  top tape out  |  top tape out  |  top tape out  |
  |     |  Tile (e-1, 0) <=+== head seam  |  Tile (e-1, 2) |
  |     |  bot tape in   |  bot tape in   |  bot tape in   |
  +-----+----------------+----------------+----------------+---> Tape X
```

Every tile is a small local computation with two kinds of boundary data:
- **Vertical interfaces (bottom $\to$ top):** the $a$ tape symbols inside the tile at the start and end of epoch $e$.
- **Horizontal interfaces (left $\leftrightarrow$ right):** the head-crossing records whenever the Turing machine's head steps across a tile seam (state, input-head positions, timestamp).

This grid turns both sides of complexity theory into one concrete picture:
1. **Upper Bounds (Space Compression):** Simulating a time-$T$ Turing machine becomes **composing Williams boards** (sequential chains `seq`, recursive trees `tree`, and parallel direct sums `direct sum`) while reusing a single shared dirty memory bank catalytically. When the seam graph is orderly (such as a single non-oblivious work tape or bounded-reversal auxiliary tapes), space drops strictly below $\sqrt{T}$ to $O(T^{2/5}\log^{3/5} T)$ (Papers 15, 18, and 19).
2. **Lower Bounds (Obstructions on $\Omega$):** Proving that no small-space machine solves a problem quickly means proving that the geometry of possible worlds $\Omega$ forces too many crossings, too many head reversals, too many long returns, or too much unglued counterfactual twist across every valid tiling (Papers 11, 12, 13, 15, 18, and 19).

```mermaid
flowchart LR
    B1["1. Book\n8-bit read-only file"] --> B2["2. 2D X x Y Book\nPages x Fields / Alice x Bob"]
    B2 --> B3["3. Spelling-Bee Game\nQuery budget -> Winner Y"]
    B3 --> B4["4. Universe Omega\nShrinking fibers S_t subset Omega"]
    B4 --> B5["5. Williams Board\nX x T spacetime tiling -> Upper & Lower Bounds"]
```

---

## Part II: Six Core Primitives Explained Like Great Software Docs

### Primitive 1: What Is a *Fractional Bit*?

#### Plain-English Intuition
Everyone knows what **1 whole bit** is: an answer to a fair yes/no question that cuts the surviving possible worlds in half (for instance, 16 worlds down to 8). A **fractional bit** measures partial information when an observation nudges probabilities slightly, or when a rare event happens only occasionally.

#### Three Concrete Toy Examples

1. **The 51% Coin (Confidence vs. Raw Entropy):**
   Suppose you are trying to predict a fair coin (`50%` heads, `50%` tails; Shannon entropy $1.0000$ bits). A weak clue nudges your posterior to `51%` heads, `49%` tails. The new Shannon entropy is:
   $$H(0.51) \;=\; -0.51\log_2(0.51) - 0.49\log_2(0.49) \;\approx\; 0.99971\text{ bits}.$$
   You only removed **$0.00029$ bits** of Shannon entropy! Yet in structured decision trees and hard-deadline games (Papers 1, 2, 3), earning even a tiny fractional bit of *predictive confidence* on the true verdict can cost vastly more queries than peeling off 1 whole bit of irrelevant input.

2. **Bayesian Surprise Bits ($-\log_2 P(Z)$):**
   Suppose an algorithm observes event $Z$ whose prior probability given everything seen so far was $P(Z)$. The **surprise** of seeing $Z$ is $-\log_2 P(Z)$ bits:
   - Seeing an event with probability $3/4$ produces $-\log_2(3/4) \approx 0.415$ bits of surprise.
   - Seeing a rare event with probability $1/1000$ produces $-\log_2(1/1000) \approx 9.966$ bits of surprise.
   Surprise is additive along any execution path. When a Turing machine rereads an old tape cell and is surprised by what it finds there, those fractional surprise bits add up and obey strict conservation laws against working space (Papers 11 and 12).

3. **The Fractional Hiding Premium ($(1 - 2p)/P$):**
   In a $P$-page spelling bee where each page carries a rare correction bit with probability $p = 2^{-b}$, masking one page's heading inside a shared parity forces an exact fractional query premium of $(1 - 2p)/P$ extra expected queries per masked page. For $P = 64$ pages and $p = 2^{-12}$, that is:
   $$\frac{1 - 2^{-11}}{64} \;=\; \frac{2047}{131072} \;\approx\; 0.015617\text{ queries}.$$
   Tiny on paper, yet exact down to the last rational digit, and it adds cleanly across multi-stage escapes (Paper 13 and Paper 19).

---

### Primitive 2: How Do We *Add Up Parallel Paths*? (And Why Path Distributions Alone Are Blind!)

#### Plain-English Intuition
A deterministic algorithm branches according to what it reads. That branching slices the universe $\Omega$ into disjoint path buckets, one bucket $\Omega_\pi$ for each root-to-leaf path $\pi$:
$$\Omega \;=\; \bigsqcup_{\pi} \Omega_\pi, \qquad p_\pi \;:=\; \Pr[\Omega_\pi].$$

To get the algorithm's **expected work**, you simply weight each path's work by the probability mass of the worlds that follow that path:
$$\mathbb{E}[\mathrm{Work}] \;=\; \sum_{\pi} p_\pi \cdot \mathrm{Work}(\pi).$$

#### Concrete 4-Path Toy Tree (16 Worlds)

```text
                      [Omega: 16 worlds]
                       /              \
            (prob 1/2)                  (prob 1/2)
            Path pi_1                    [8 worlds]
            Work = 2                      /      \
                                (prob 1/4)        (prob 1/4)
                                Path pi_2          [4 worlds]
                                Work = 3            /      \
                                          (prob 1/8)        (prob 1/8)
                                          Path pi_3         Path pi_4
                                          Work = 4          Work = 4

Expected Work = (1/2)*2 + (1/4)*3 + (1/8)*4 + (1/8)*4
              =   1.00  +   0.75  +   0.50  +   0.50  =  2.75 queries
```

Along each individual path $\pi$, Paper 12's **compositional path calculus** composes execution fragments associatively ($P_{AC} = P_{AB} \circ P_{BC}$) and scores the geometry of each trajectory via its long-return complexity $\Lambda(\pi) = \min_{r \ge 1}\bigl(r + \sqrt{F_r(\pi)\log_2(F_r(\pi)+2)}\bigr)$, where $F_r(\pi)$ counts how many times the head returns to a previously visited cell after wandering at least distance $r$ away (granting 1 free long return per cell).

#### The Deep Surprise: Identical Path Distributions, Polynomially Different Work!

At first glance, you might guess that if two games produce the **exact same probability distribution over all execution paths and winners**, they must have the exact same computational cost.

**That guess is false.** Consider two pointer-walk games on the same random book of $P$ rows:
- **Ordinary Pointer Book:** Whenever the walk enters row $u$, the next address is $A(u)$.
- **First-Visit Dated Pointer Book:** Let $i(u)$ be the step number of the *first* visit to row $u$. On that visit and any later visit to $u$, the next address is $A(u) \oplus b_{i(u)}$, where $b_0, b_1, \dots$ are fixed public masks.

There is an exact, measure-preserving **bijection of possible worlds** $\Phi : \Omega \to \Omega$: given any dated book, trace its walk and XOR the pad of each visited row $u$ by its first-visit mask $b_{i(u)}$ once. The resulting ordinary book traces the **exact same sequence of addresses, the exact same revisits, the exact same prefix entropies, and the exact same winner**!

Yet under bounded feedback batches (specifically $h + 1 - \ell$ batches), the optimal expected query costs separate by a **polynomial factor**:
- Ordinary Pointer Book: $n^{1/2 + o(1)}$ queries.
- Dated Pointer Book: $n^{3/4 + o(1)}$ queries (an $n^{1/4 - o(1)}$ polynomial gap!).

**Why?** Because a preparatory query in the Ordinary book answers the same question no matter *when* the walk arrives at row $u$. In the Dated book, entering the same row $u$ at two different counterfactual dates sends the walk to two different destinations, so branches across $\Omega$ can no longer share the same prepared fragment!

> **Takeaway:** Computational work is a **counterfactual-gluing invariant** across branches of $\Omega$, not a path-distribution invariant. *(Note: the summary-level counterpart of this phenomenon in Primitive 5 is fully verified in Paper 13 and Lean 4; the universe-level Dated-Book polynomial separation belongs to our active research track currently undergoing independent audit.)*

---

### Primitive 3: How Do You *Borrow Dirty Memory* Without Wiping It? (Catalytic Computing)

#### Plain-English Intuition & Software Analogy
Imagine your service has only 1 KB of clean RAM, sitting next to a 10 GB in-memory cache owned by another customer. You are strictly forbidden from corrupting that 10 GB buffer: when your function returns, every single bit must match its original value. Can that arbitrary, unknown "dirty" buffer still help you compute using less clean RAM?

In 2014, Buhrman, Cleve, Koucký, Loff, and Speelman proved a remarkable answer: **yes!** And in 2024–2025, Cook and Mertz and Williams showed how catalytic borrowing compresses tree evaluation and general Turing machine simulation to $O(\sqrt{T\log T})$ space.

#### Concrete 4-Line XOR Walkthrough (Reversible Borrowing)
Suppose dirty register `buf` initially holds unknown secret bits `c`, and you want to temporarily store `x` inside it:

```text
Start:      buf = c                 (unknown data; must be preserved!)
1. Borrow:  buf = buf XOR x         (buf now holds c XOR x)
2. Use:     ... read buf reversibly while keeping track of the offset ...
3. Restore: buf = buf XOR x         (buf is now (c XOR x) XOR x = c!)
```

Wait: how can you compute a **nonlinear** operation like `x * y` (the AND of two bits, or multiplication over a finite field $\mathbb{F}_{2^k}$) using dirty registers, when `buf_a` holds `c_a XOR x` and `buf_b` holds `c_b XOR y`? If you multiply them directly, you get dirty cross-terms:
$$(c_a \oplus x)(c_b \oplus y) \;=\; c_a c_b \;\oplus\; c_a y \;\oplus\; x c_b \;\oplus\; x y.$$
Watch what happens when you XOR into a dirty output register `buf_z` (initially holding `c_z`) across **four reversible steps** that toggle `x` and `y` in and out:

| Step | Action on `buf_a` | Action on `buf_b` | Value XORed into `buf_z` |
|---:|---|---|---|
| 1 | `buf_a = c_a ^ x` | `buf_b = c_b ^ y` | `(c_a ^ x)(c_b ^ y) = c_a c_b ^ c_a y ^ x c_b ^ x y` |
| 2 | toggle `x` off (`c_a`) | keep `c_b ^ y` | `c_a (c_b ^ y)      = c_a c_b ^ c_a y` |
| 3 | toggle `x` on (`c_a ^ x`) | toggle `y` off (`c_b`) | `(c_a ^ x) c_b      = c_a c_b ^ x c_b` |
| 4 | toggle `x` off (`c_a`) | keep `c_b` | `c_a c_b            = c_a c_b` |
| **Net** | **restored to `c_a`!** | **restored to `c_b`!** | **All dirt cancels: `buf_z = c_z ^ (x * y)`!** |

Check every term in the right column: `c_a c_b` appears 4 times (`4 mod 2 = 0`), `c_a y` appears twice (`2 mod 2 = 0`), `x c_b` appears twice (`2 mod 2 = 0`), and `x * y` appears once! Every dirty register returns to its exact original state (`c_a`, `c_b`), and `buf_z` has cleanly absorbed `x * y` on top of its own unknown dirt `c_z`!

#### Lifting to the Doubly-Catalytic Board Tree (Papers 6, 7, 15, 19 & Lean 4)
Over finite fields $\mathbb{F}_{2^{2\mu}}$ (using packed Lagrange indicators $L_y(z) = 1 \oplus (z \oplus y)^{2^\mu - 1}$), this exact cancellation idea powers two nested layers at once:
1. **Inner catalytic layer (4 dirty banks):** evaluates an atomic non-oblivious Turing machine Williams board in $O(T^{2/5}\log^{3/5} T)$ space while restoring all 4 banks bit-for-bit (Paper 15).
2. **Outer catalytic layer (3 dirty banks):** evaluates a depth-$d$ binary recursion tree of $2^{d+1} - 1$ Williams boards by running Cook–Mertz interpolation over the tree, eliminating the $d$ multiplier on interface width $I$ and reducing space from clean-pebble DFS $O(d\cdot I + S_{\mathrm{atom}})$ down to **$O(I + d\log(I+2) + S_{\mathrm{atom}})$** while restoring all 7 dirty banks bit-for-bit (Paper 19 and [`CatalyticLinearTypeWitnesses.lean`](verification/lean/CatalyticLinearTypeWitnesses.lean))!

---

### Primitive 4: Ribbon vs. Tangled Harness (1 Tape vs. Bounded-Reversal Multi-Tape vs. General 2-Tape Beneš)

#### Plain-English Intuition & Physical Analogy
Why can we simulate a single non-oblivious work tape in $O(T^{2/5}\log^{3/5} T)$ space, well below Williams's $O(\sqrt{T\log T})$, yet hit a wall when two unrestricted tapes run together?

Picture the difference between a **flat ribbon** and a **tangled wiring harness**:

```text
FLAT RIBBON (1 Work Tape)                  TANGLED HARNESS (2 Freely Reversing Tapes / Benes)
+----+----+----+----+----+                 In:   0    1    2    3    4    5    6    7
| T0 | T1 | T2 | T3 | T4 |                       | \/ |    | \/ |    | \/ |    | \/ |
+----+----+----+----+----+                       | /\ |    | /\ |    | /\ |    | /\ |
  clean local seams between                      |    \____/    \____/    \____/    |
  adjacent width-a tiles                         |____/    \____/    \____/    \____|
  --> O(T^{2/5} log^{3/5} T)                     |    \________/    \________/      |
                                                 |________/    \________/           |
                                           Out:  pi(0) pi(1) ... routes ALL cyclic shifts!
                                                 treewidth >= m/4 - 1  -->  Omega(sqrt(T / log T))
```

1. **One Unrestricted Tape (`Paper 15`):** A single head moves at speed 1 along a 1D line. By Paterson's shifted tiling (choosing a shift $r \in \{0, \dots, a-1\}$ by pigeonhole so seam crossings stay small) and 4-bank characteristic-2 catalytic epoching, every deterministic non-oblivious 1-work-tape Turing machine runs in **$O(T^{2/5}\log^{3/5} T)$** space!
2. **One Unrestricted Tape + Bounded-Reversal or 1-Free-Return Auxiliary Tapes (`Paper 18` & `Paper 19`):** Now attach $q$ full-speed, full-space, full-write auxiliary tapes.
   - If the auxiliary tapes make at most $k$ combined head reversals (like multi-pass streaming buffers or $k$-turn pushdown stacks), we slice the run into $m \le k + 1$ monotone sweeps, yielding **$O((k+1)^{3/5} T^{2/5}\log^{3/5} T + (k+1)\log T)$**, which beats $O(\sqrt{T})$ all the way up to $k = o(T^{1/6}/\log T)$!
   - Even better: if the auxiliary tapes make $\Theta(T)$ reversals but few long returns $F_r(\Sigma_{\mathrm{aux}})$ (granting **1 free long return per cell**, grade $!_1$), rolling radius-$2r$ caches keep space strictly below $\sqrt{T}$ across the exact open polygon **$4\rho + 6\phi < 1$** (where $r = T^\rho$ and $F_r + 1 = T^\phi$)!
3. **Two Freely Reversing Tapes (`Paper 19`):** Grant just **2 free long returns (3 visits)** per cell on Tape 2 (grade $!_2$), and the flat ribbon shatters! Even with **zero movement entropy** (100% input-oblivious heads), an explicit 2-work-tape Turing machine executes the full $(2d-1)$-stage **Beneš permutation network** in time $T = \Theta(N\log N)$ while visiting every Tape-2 cell at most 3 times ($F_r^{(2)}(\Sigma_2) = 0$ for every $r \ge 1$). Because the Beneš graph routes all $m$ cyclic shifts via vertex-disjoint paths (max load $\le m$), a 4-line balanced-separator proof establishes treewidth **$\mathrm{tw}(G_{\mathrm{Ben}}(m)) \ge m/4 - 1 = \Omega(V/\log V)$**, locking block-separator simulations at $\Omega(\sqrt{T/\log T})$!

#### The Linear-Logic 2-Board Coupling Taxonomy (`⊕` vs. `&` vs. `×_T`)

In Linear Logic (following Jean-Yves Girard), these three regimes correspond to three classic ways of combining two boards:

| Coupling Mode | Symbol | Machine Architecture | Deterministic Space Scale | Strict 10th-Power Separation (Lean 4) |
|---|---|---|---|---|
| **Additive Disjoint (Direct Sum)** | `⊕` | $m$ independent boards sharing one restored catalytic bank | **$O(T^{1/5}\log^{3/5} T)$** at balanced $m = \sqrt{T}$ ($m^{2/5}$ savings!) | $T^2$ |
| **Stratified Phases (With)** | `&` | 1 unrestricted tape + $!_0 / !_1$ bounded-reversal or bounded-return aux tapes | **$O(T^{2/5}\log^{3/5} T)$** (sub-$\sqrt{T}$ on $4\rho + 6\phi < 1$) | $T^4$ |
| **Entangled Product** | `×_T` | 2 mutually coupled $!_2$ tapes (Beneš wiring harness) | **$O(\sqrt{T\log T})$** (coupled AM-GM dual $4T \le (a+b)^2$) | $T^5$ |

---

### Primitive 5: Equal-Entropy Join-Key Hash vs. Metadata Hash (Why Shannon Entropy Is Blind to Computational Power, and Why Non-Abelian $A_5$ Holonomy Matters!)

#### Plain-English Intuition & Database Analogy
Suppose Alice has a database record $x$ and Bob has a database record $y$. Each record has three independent parts:
- a secret 1-bit sign ($x_1$ for Alice, $y_1$ for Bob),
- an $m$-bit metadata header ($P = x_{2:m+1}$ for Alice, $Q = y_{2:m+1}$ for Bob),
- an $m$-bit join key ($A(x)$ for Alice, $B(y)$ for Bob).

They want to compute the masked inner-product verdict:
$$Y(x, y) \;=\; (-1)^{\,x_1 \;+\; y_1 \;+\; A(x)\cdot B(y)}.$$

Now compare two $m$-bit public hash summaries handed to Alice and Bob before they talk:
- **Join-Key Hash:** $H \;=\; A(x) \oplus B(y)$
- **Metadata Hash:** $D \;=\; P \oplus Q$

#### Identical Statistics, Opposite Computational Power

Look at every standard information-theoretic measurement of $H$ and $D$:

| Measurement | Join-Key Hash $H = A(x)\oplus B(y)$ | Metadata Hash $D = P\oplus Q$ |
|---|---|---|
| Shannon entropy | exact $m$ bits | exact $m$ bits |
| Mutual information with verdict $I(\text{hash}; Y)$ | $0$ bits | $0$ bits |
| Alice's full joint distribution $(x, \text{hash}, Y)$ | product uniform! | **identical** product uniform! |
| Bob's full joint distribution $(y, \text{hash}, Y)$ | product uniform! | **identical** product uniform! |
| Residual conditional mutual info $I(x; y \mid \text{hash})$ | exact $m$ bits | exact $m$ bits |
| **Interactive communication needed to find $Y$** | **2 bits (100% exact certainty!)** | **$\Omega(m)$ bits (bias $\le 2^{(c-m)/2}$!)** |

With $H$, Alice computes $B(y) = A(x) \oplus H$, evaluates $A(x)\cdot B(y) \oplus x_1$, and sends 1 bit to Bob; Bob XORs $y_1$ and announces $Y$ with zero error. With $D$, even after fixing $P$ and $Q$, $A(x)$ and $B(y)$ remain completely independent, so any $c$-bit protocol has mean bias at most $2^{(c-m)/2}$!

#### What Detects the Difference? 4-Cycle Holonomy!
Take any 4-cycle of compatible record pairs $(x, y) \to (x, y') \to (x', y') \to (x', y) \to (x, y)$ sitting inside one fixed value of the summary. Multiply the four verdicts around the loop:

```text
   (x,  y)  ----same row x---->  (x,  y')
      ^                             |
      |                             |
  same col y                    same col y'
      |                             |
      |                             v
   (x', y)  <---same row x'----  (x', y')

Product around the loop:
  Hol_Y(C_4) = Y(x,y) * Y(x,y') * Y(x',y') * Y(x',y)
             = (-1)^{(A(x) XOR A(x')) . (B(y) XOR B(y'))}
               (the one-time pads x_1, x'_1, y_1, y'_1 appear twice and CANCEL!)
```

- Inside any fiber of the **Join-Key Hash $H = h$**, the pairs $(x, y)$ and $(x, y')$ share $x$, forcing $B(y) = A(x) \oplus h = B(y')$, and symmetrically $(x, y)$ and $(x', y)$ force $A(x') = B(y) \oplus h = A(x)$. Thus $A(x) \oplus A(x') = 0$ and $B(y) \oplus B(y') = 0$, giving **$\mathrm{Hol}_Y(C_4) \equiv +1$** (**flat** fiber $\implies$ splits into a 2-bit protocol!).
- Inside any fiber of the **Metadata Hash $D$**, $A$ and $B$ vary freely, so $\mathrm{Hol}_Y(C_4)$ oscillates between $+1$ and $-1$ (**curved** fiber $\implies$ exponential communication lower bound!).

#### Stepping Up to Non-Abelian $A_5$ Holonomy (Papers 13 and 19)
Over the abelian group $\mathbb{Z}_2$, a clever player can still save queries using a **gauge symmetry**: multiplying every masked page by a shared hidden bit $u \in \mathbb{Z}_2$ costs only a handful of extra heading parities (for instance, `+5` bits at $r = 6$).

What happens when we replace abelian $\mathbb{Z}_2$ headings with elements of a **non-abelian simple group** like $A_5$ (the 60 rotational symmetries of an icosahedron, which has trivial center $Z(A_5) = \{e\}$ and equals its own commutator subgroup $[A_5, A_5] = A_5$)?
1. **Abelian blindness:** Because $[A_5, A_5] = A_5$, *every* abelian character trace vanishes identically on $A_5$ commutators, yet irreducible non-abelian representation theory (Peter–Weyl decay) still separates flat from curved fibers sharply (Paper 13).
2. **Exact gauge-orbit collapse:** On commutator verdicts $Y^{\mathrm{comm}}(h, c) = [h, c]$ and two-sided quadratic verdicts $Y^{\mathrm{quad}}(h, c) = h c h$, our Lean-verified stabilizer law proves that the group of outer-factorable gauge symmetries has exact size **$|\mathcal{G}_{\mathrm{out}}(G)| = |Z_2(G)| \cdot |Z(G)|$**. Non-abelianness alone is not enough (nilpotent $D_4$ still keeps $8 \cdot 2 = 16$ gauge symmetries!), whereas centerless $S_3$ and simple $A_5$ collapse completely to $\{(e, e)\}$!
3. **Word-map explosion ($60^{60}$ maps!) and $16\times$ matrix multiplier:** On interleaved word-map addresses, abelian $\mathbb{Z}_2$ saturates at 2 maps (1 bit), nilpotent $D_4$ at 32 maps (5 bits), and centerless solvable $S_3$ at 162 maps (7.34 bits), whereas simple $A_5$ is functionally complete (Maurer–Rhodes), exploding to all **$60^{60}$ functions** (354.41 bits), and its faithful 4D representation $A_5 \hookrightarrow \mathrm{GL}_4(\mathbb{F}_2)$ multiplies $\mathbb{F}_2$-linear hiding cost by **$16\times$** (`+80` bits vs. `+5` at $r = 6$)!

---

### Primitive 6: Proofs as Programs, Lower Bounds as Empty Types (`QCLNL` Curry–Howard Rosetta Stone)

#### Plain-English Intuition
In type theory and programming languages, the **Curry–Howard–Lambek correspondence** identifies logical propositions with types and mathematical proofs with executable programs.

In Paper 19 and its companion Pure Lean 4 kernel ([`CatalyticLinearTypeWitnesses.lean`](verification/lean/CatalyticLinearTypeWitnesses.lean)), we turn our entire complexity-theory suite into **Quantitative Catalytic Linear–Nonlinear Dependent Type Theory (`QCLNL`)**:
- **Every space-compression upper bound** is a literal executable Lean 4 witness `CatBoard C I O` whose type includes a kernel-checked restoration proof `restore : ∀ c x, (run c x).1 = c`. If a single bit of dirty memory is ever leaked or un-restored, the program does not type-check!
- **Every complexity lower bound** is a **quantitative logical relation** (`QuantitativeLR`) proving that the solver type `Solver Y budget` is **uninhabited** (`IsEmpty`, meaning `Solver Y budget -> False`) whenever the capacity of `budget` falls strictly below the semantic demand of verdict `Y`!

#### The `QCLNL` Rosetta Stone

| Everyday Computing Idea | `QCLNL` Type-Theoretic Construct | Complexity-Theoretic Meaning | Pure Lean 4 Witness (`CatalyticLinearTypeWitnesses.lean`) |
|---|---|---|---|
| Borrow dirty RAM & restore every bit | Linear catalytic morphism $C \otimes A \multimap C \otimes B$ (Benton LNL) | Catalytic Williams board & ping-pong chain strictly beating Savitch | `CatBoard`, `CatBoard.chain` (Flagship 1) |
| Recursion tree sharing 1 dirty bank | Dependent indexed tree `BoardTree C I d` & streaming fold | Doubly-catalytic Cook–Mertz $\times$ board tree ($O(I + d\log I + S_{\mathrm{atom}})$) & $m^{2/5}$ compression | `BoardTree.evalCat`, `CatBoard.directSumFold` (Flagship 2) |
| Return budget on auxiliary tapes | Girard Bounded Linear Logic grades $!_0, !_1, !_2$ | Sub-$\sqrt{T}$ open polygon $4\rho + 6\phi < 1$, threshold $16\lambda < 1$, and $!_2$ cliff | `FreeReturnGrade`, `sub_sqrt_open_polygon_iff` (Flagship 3) |
| How two boards couple in space-time | Linear connectives `⊕` vs. `&` vs. `×_T` | Strict hierarchy $T^{1/5} < T^{2/5} < T^{1/2}$ & Beneš $\mathrm{tw} \ge m/4 - 1$ | `CouplingMode`, `benes_treewidth_quarter_bound` (Flagship 4) |
| Adaptive branching & impossibility | Dependent $\Sigma/\Pi$ branching + Quantitative Logical Relations | Weighted possible-worlds sum + `IsEmpty (Solver Y budget)` | `QProg`, `QuantitativeLR`, `uninhabited_solver_from_logical_relation` (Flagship 5) |
| Minimizing over all legal rewrites | System F parametricity / Left Kan Extension $\mathrm{Lan}_{\mathrm{Sem}}\Phi$ | Weakly-terminal gauge orbit collapse $|\mathcal{G}_{\mathrm{out}}| = |Z_2|\cdot|Z|$ ($S_3, A_5$ vs. $D_4$) | `quad_outer_gauge_iff`, `simple_full_comm_outer_gauge_collapse` (Flagship 6) |

#### Where the Open Frontier Sits (`!_2` + `AND`)
This Rosetta Stone pinpoints the exact remaining wall. On one side, $!_1$ ribbons compress cleanly below $\sqrt{T}$ (`&`, $T^{2/5}$); on the other side, pure linear/XOR updates compress freely. Breaking below $O(\sqrt{T\log T})$ deterministic space for general two-work-tape Turing machines sits squarely at the intersection of **`!_2` (2-free-return Beneš wiring)** and **nonlinear `AND` coupling**, where both flat ribbon tiling and single-variable Frobenius round composition hit proved barriers (Papers 17, 18, and 19).

---

## Part III: Where to Go Next (4 Thematic Reading Tracks)

You do not need to read Papers 1 through 21 linearly. Pick the track that matches your interests:

### Track 1: Possible Worlds, Bayesian Surprise, and Hard-Deadline Games
*Start here if you care about decision trees, information theory, probability, and why certainty costs dramatically more than near-certainty.*
- **[Paper 1](papers/paper1-certainty-vs-approximation-trees.md):** Certainty vs. approximation on balanced alternating trees under hard query deadlines.
- **[Paper 2](papers/paper2-order-dissipation-and-hard-deadline-cliffs.md):** Discovery-order dissipation and hard-cap certainty cliffs ([`AvoidanceCount.lean`](verification/lean/AvoidanceCount.lean), [`AutomatonCounterexample.lean`](verification/lean/AutomatonCounterexample.lean)).
- **[Paper 3](papers/paper3-renyi-entropy-phase-transition.md):** Exact discontinuous Rényi entropy phase transition at $\alpha_c = 1$ across rearranged perspectives.
- **[Paper 4](papers/paper4-structural-vs-semantic-certainty-bounded-state.md):** Structural short-circuiting pebbling vs. order-free bounded-state semantic certainty.
- **[Paper 5](papers/paper5-explicit-shannon-layouts.md):** Explicit $O(\log N)$-space multi-layout Shannon expanders via $\mathrm{PGL}_2(\mathbb{F}_q)$ LPS pair graphs.
- **[Paper 12](papers/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.md):** Compositional path calculus, Bayesian cylinder concentration, Williams boards, and motion-entropy blocker conservation ([`PossibleWorldsPathAndEntropy.lean`](verification/lean/PossibleWorldsPathAndEntropy.lean)).
- **[Paper 16](papers/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.md):** Nonlinear certificates, overlapping-sibling skip-tree submartingales, and non-abelian forecasting ([`NonObliviousOneTapeAndBayesianLaws.lean`](verification/lean/NonObliviousOneTapeAndBayesianLaws.lean)).

### Track 2: Catalytic Memory, Reversible Algebra, and Sub-$\sqrt{T}$ Space Compression
*Start here if you care about space-bounded algorithms, catalytic computing, planar/minor-closed circuits, and beating $\sqrt{T}$ on Turing machines and RAMs.*
- **[Paper 6](papers/paper6-catalytic-algebraic-pebbling.md):** Catalytic algebraic pebbling, clean-slack cliffs, and Three-Tier width-3 compilers ([`CatalyticTailCollapse.lean`](verification/lean/CatalyticTailCollapse.lean), [`ThreeTierWidth3.lean`](verification/lean/ThreeTierWidth3.lean)).
- **[Paper 7](papers/paper7-dirty-cross-char-and-mixed-radix-crt.md):** Dirty-to-dirty cross-characteristic converters and $O(\sqrt{T}\log\log T)$ pure-dirty structured `TreeEval` ([`DirtyCrossCharLift.lean`](verification/lean/DirtyCrossCharLift.lean), [`UnifiedConverterAndCompanion.lean`](verification/lean/UnifiedConverterAndCompanion.lean)).
- **[Paper 8](papers/paper8-nondet-alternating-catalytic-and-witness-work.md):** Nondeterministic and alternating catalytic computation and all-$R$ catalytic communication hierarchies ([`NondetCatalyticPebbles.lean`](verification/lean/NondetCatalyticPebbles.lean)).
- **[Paper 10](papers/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.md):** Oracle-free $O(T^{2/5}\log^{1/5} T)$ space for planar, bounded-genus, and apex circuits plus dimension-free $O(T^{2/3}\log^{1/3} T)$ non-oblivious RAM simulation ([`GeometricCatalyticSimulation.lean`](verification/lean/GeometricCatalyticSimulation.lean)).
- **[Paper 14](papers/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.md):** All proper $K_h$-minor-free circuits in $O_h(T^{2/5}\log^{1/5} T)$, universal nested $r$-division barrier, $O(T^{3/8}\log^{1/2} T)$ seam divide-and-conquer, and Serret trinomial towers ([`ConstructiveHolonomyAndSubTwoFifths.lean`](verification/lean/ConstructiveHolonomyAndSubTwoFifths.lean)).
- **[Paper 15](papers/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.md):** Non-oblivious single-work-tape Turing machines in $O(T^{2/5}\log^{3/5} T)$ space and complete hybrid-memory phase diagrams ([`NonObliviousOneTapeAndBayesianLaws.lean`](verification/lean/NonObliviousOneTapeAndBayesianLaws.lean)).
- **[Paper 18](papers/paper18-bounded-reversal-multitape-and-frobenius-barriers.md):** Bounded-reversal multi-tape compression in $O((k+1)^{3/5} T^{2/5}\log^{3/5} T)$ space and unconditional subexponential/Mersenne-polynomial arbitrary-wrap Frobenius round barriers ([`BoundedReversalAndFrobeniusSubexpLaws.lean`](verification/lean/BoundedReversalAndFrobeniusSubexpLaws.lean)).
- **[Paper 19](papers/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md):** Path-calculus $!_1$ polygon $4\rho + 6\phi < 1$, 7-bank doubly-catalytic Williams-board binary trees, and 3-bank deterministic-cache Bit-RAM compression ([`CatalyticLinearTypeWitnesses.lean`](verification/lean/CatalyticLinearTypeWitnesses.lean)).
- **[Paper 20](papers/paper20-unified-non-oblivious-space-compression-and-frobenius-closure.md):** Shared-bank symmetric polygon $4\rho + 4\phi < 1$, adaptive short-sweep compression, heavy-hitter `MG-Bypass` Zipf Bit-RAMs & adaptive-cut $T^{2/3}$ epoch barriers, near-linear $k^{1+o(1)}$ Frobenius closure, monotone serpentine crossover dichotomy, and bounded-defect evaluators shattering $T^{2/5}$ and $T^{3/8}$.

### Track 3: Non-Abelian $A_5$ Holonomy, Sheaves, and Counterfactual Gluing
*Start here if you care about why Shannon entropy misses work, cohomology/sheaves over $\Omega$, category theory, and non-abelian $A_5$ group programs.*
- **[Paper 12](papers/paper12-possible-worlds-path-calculus-williams-boards-and-motion-entropy.md):** Path calculus, forward meetings, and motion-entropy conservation ([`PossibleWorldsPathAndEntropy.lean`](verification/lean/PossibleWorldsPathAndEntropy.lean)).
- **[Paper 13](papers/paper13-constructive-holonomy-nonabelian-sheaves-and-weakly-terminal-orbits.md):** Constructive 4-cycle holonomy, non-abelian $A_5$ commutator sheaves, Left Kan Extension rewrite-closure infima, and weakly-terminal gauge orbits ([`ConstructiveHolonomyAndSubTwoFifths.lean`](verification/lean/ConstructiveHolonomyAndSubTwoFifths.lean)).
- **[Paper 16](papers/paper16-nonlinear-certificates-skip-tree-rounds-and-nonabelian-forecasting.md):** Derived-length extinction ladder $C_2 < S_3, A_4 < S_4 < \mathrm{GL}_2(\mathbb{F}_3) < A_5$ and height-5 $A_5$ Peter–Weyl bounds ([`NonObliviousOneTapeAndBayesianLaws.lean`](verification/lean/NonObliviousOneTapeAndBayesianLaws.lean)).
- **[Paper 19](papers/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md):** Universal outer-factorable stabilizer laws $|\mathcal{G}_{\mathrm{out}}(G)| = |Z_2(G)|\cdot|Z(G)|$, centerless and simple-group collapse, $60^{60}$ Maurer–Rhodes explosion, and $16\times$ matrix-bilinear multiplier ([`CatalyticLinearTypeWitnesses.lean`](verification/lean/CatalyticLinearTypeWitnesses.lean)).
- **[Paper 21](papers/paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.md):** Five-Axis Compound Invariant Algebra ($\mathbf{L1}$--$\mathbf{L10}$), universal simple-group diagonal commutator generation, exact group-inversion rectangle multiplicativity ($A_5$ saturating $100\%$ entropy), capacity-bounded nonlinear $\Omega(r\epsilon N)$ multi-cut scaling breaking static MDS, $100\%$ free-broadcast $\operatorname{TC}$-churn floors, and $\Psi_{\mathrm{global}}$ zeroing all 5 known $O(N)$ 1D killers ([`CompoundAxisLaws.lean`](verification/lean/CompoundAxisLaws.lean)).

### Track 4: Unconditional `SAT`/`PH` Time–Space Tradeoffs, Reread Surprises, and Quantitative Type Theory (`QCLNL`)
*Start here if you care about unconditional lower bounds for `SAT` and the Polynomial Hierarchy, stack-book phase transitions, and machine-checked Lean 4 foundations.*
- **[Paper 9](papers/paper9-exact-algebraic-sat-ph-separator-bounds.md):** Exact degree-6 and degree-10 algebraic `SAT`/`PH` time lower bounds on single-work-tape TMs and separator models ([`SeparatorAlternationLaws.lean`](verification/lean/SeparatorAlternationLaws.lean)).
- **[Paper 11](papers/paper11-reread-surprises-stack-book-and-crossing-depth-sat.md):** Reread-surprise $\leftrightarrow$ `DTISP`/`DSPACE` spectrum, Golden Ratio $\varphi \approx 1.618034$ and Metallic Mean $\frac{k+\sqrt{k^2+4}}{2}$ `SAT`/`PH` exclusions, and the $p=1$ vs. $p=2$ vs. $p \ge 3$ Stack-Book phase transition ([`RereadSpaceSpectrum.lean`](verification/lean/RereadSpaceSpectrum.lean), [`StackBookPhaseTransition.lean`](verification/lean/StackBookPhaseTransition.lean), [`GoldenRatioReentryLaws.lean`](verification/lean/GoldenRatioReentryLaws.lean)).
- **[Paper 17 (Rev. 2)](papers/paper17-algebraic-alternation-trading-phase-map-and-frobenius-rounds.md):** Universal cubic alternation-trading law, complete $\mathcal{S}_4^+$ algebraic closure iff $k \in \{2, 3, 4\}$, full-tax bracket $5 \le k_{\min}(1) \le 13$ (finite check $k = 5, \dots, 12$), exact chained depth-$0$/depth-$1$ ridge-family limit $2 - \sqrt{2/3}$, and non-wrapping Frobenius composed-round barrier $R < 2.885 k + 1$ ([`AlgebraicAlternationAndFrobeniusLaws.lean`](verification/lean/AlgebraicAlternationAndFrobeniusLaws.lean)).
- **[Paper 18](papers/paper18-bounded-reversal-multitape-and-frobenius-barriers.md)** & **[Paper 19](papers/paper19-quantitative-catalytic-type-theory-board-algebras-and-cache-compression.md)**: Arbitrary-wrap Frobenius barriers, bounded-reversal multi-tape `DSPACE(n)` lower bounds, and the full `QCLNL` Curry–Howard–Lambek kernel ([`BoundedReversalAndFrobeniusSubexpLaws.lean`](verification/lean/BoundedReversalAndFrobeniusSubexpLaws.lean), [`CatalyticLinearTypeWitnesses.lean`](verification/lean/CatalyticLinearTypeWitnesses.lean)).
- **[Paper 20](papers/paper20-unified-non-oblivious-space-compression-and-frobenius-closure.md)** & **[Paper 21](papers/paper21-five-axis-compound-invariant-algebra-and-nonabelian-multicut-redundancy.md)**: Near-linear $k^{1+o(1)}$ Frobenius closure locking composed-round peak accounting at $T^{2/5 - o(1)}$, bounded-defect sub-$T^{2/5}$ serpentine compression, and the Pure Lean 4.37.1 mechanized 5-Axis Compound Invariant Algebra ([`CompoundAxisLaws.lean`](verification/lean/CompoundAxisLaws.lean)).

---

## Verifying Everything Yourself

Every theorem in this suite is backed by executable verification:
- **46 zero-dependency Python 3 suites** (standard library only, run via `python3 -B verify_all.py`, or `python3 -B verify_all.py --full` to include all 4 heavy Paper 19–20 live zero-copy suites totaling `99,054,118` recursive catalytic calls) and **9 C++17 large-scale drivers** (`--cpp`).
- **19 Pure Lean 4.37.1 formalization modules** (`49,155` lines of code, `1,959` theorems and lemmas, `129` flagship `#print axioms` theorems, zero Mathlib, zero external imports, zero `sorry`, zero compiler warnings, strictly standard Lean 4 core axioms; compile all 19 via `python3 -B verify_all.py --lean`).

See [`README.md`](README.md) for direct browser PDF links, [monadic.github.io/complexity/](https://monadic.github.io/complexity/) for the online portal, [`RESEARCH-GUIDE.md`](RESEARCH-GUIDE.md) for macro-free theorem summaries, and [`llms.txt`](llms.txt) for AI-agent indexing.
