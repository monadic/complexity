# Intuition First: Worked Examples Before Any Theorem

**Author:** Alexis Richardson, ConfigHub Inc. (`github.com/monadic/complexity`), with AI research assistance from Gemini Neon, ChatGPT Astra and Claude Fable.  
**Status:** AI-assisted preprints; cross-checked by three AI systems; not peer reviewed.  
**Prerequisites:** Comfort with binary strings, XOR and basic probability. Every idea below starts with a small example you can trace by hand.

When a deterministic computer solves a problem in $T$ steps, how much memory does it need to replay the calculation, and what structural barriers force a machine to spend time? This primer introduces the concrete mental models behind the 21 preprints in this repository before any formal notation or theorem.

> **Scope note:** This work makes **no claims** on `P` vs. `NP`, `L` vs. `P`, or `P` vs. `PSPACE`. Every separation proved in these preprints governs an explicit bounded-resource model, and every simulation below $\sqrt{T}$ space runs in super-polynomial time. The Lean 4 modules check finite algebraic, arithmetic and counting steps; all asymptotic machine simulations and lower bounds are proved on paper.

Part I climbs a five-step ladder from an 8-bit input string to Williams's spacetime boards. Part II works through three concrete mechanisms: borrowing pre-filled ("dirty") memory without wiping it, choosing a sparse tile cut on a one-tape Turing machine, and distinguishing two equal-entropy summaries via 4-cycle holonomy.

---

## Part I: The Five-Step Ladder

### Step 1: A Book (A Concrete Input Instance)

A **book** is a read-only input file of $n$ bits sitting on disk before the program starts. Think of an 8-bit book $B \in \{0, 1\}^8$:

```text
Index:     0   1   2   3   4   5   6   7
         +---+---+---+---+---+---+---+---+
Book B:  | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 0 |
         +---+---+---+---+---+---+---+---+
                   ^
             read-only cursor
```

Nothing changes inside the book while the algorithm runs. You may inspect bits one by one, compute parities across regions or scan the book in several passes, while the book itself stays fixed.

### Step 2: A 2D $X \times Y$ Book (Pages, Tables and Two-Party Records)

Programs rarely treat an input as an unstructured string. A **2D $X \times Y$ book** organizes the same $n$ bits into rows and columns. Two views recur across the repository:

1. **A Page-and-Field Table (Pointer Book):** $P$ pages (rows) by structured fields (columns). Here is a $4 \times 4$ book with 4 pages, where each page stores a 1-bit heading $a_i$, a 2-bit pointer $w_i$ to another page, and a 1-bit rare correction flag $e_i$:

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

2. **A Two-Page Product Book ($\mathcal{X} \times \mathcal{Y}$):** Split the book into a left page $x \in \mathcal{X}$ (held by Alice) and a right page $y \in \mathcal{Y}$ (held by Bob). All books then form a 2D grid whose rows are left pages $x$ and whose columns are right pages $y$. Any communication protocol or public summary slices this grid into sub-tables (rectangles or bipartite graphs).

### Step 3: A Game on a Book (The Spelling Bee)

A **game on a book** turns a book into a decision problem with an explicit resource budget:

- **Setup:** Nature draws a secret book $B$ from a known probability distribution (usually independent fair coin flips, or fair headings with rare corrections).
- **The Verdict:** A rule $Y(B) \in \{0, 1\}$ (or $\{-1, +1\}$) defines the single winning bit for book $B$.
- **The Judge:** A small-memory judge verifies $Y(B)$ directly by following the rule (for instance, chasing pointers in $O(\log n)$ memory).
- **The Player (Algorithm):** The player announces $Y(B)$ inside a tight cap: a hard query deadline, a bounded number of feedback rounds, a small public summary or limited working memory.

Take the $4 \times 4$ pointer book from Step 2 with the rule: *"Start at Page 0, follow one pointer to reach target page $J$, and output $Y(B) = a_J \oplus e_J$."*

```text
Step 1: Player reads Page 0 pointer  -->  w_0 = 10  (target page is J = 2)
Step 2: Player jumps to Page 2       -->  reads a_2 = 0 and correction e_2 = 1
Step 3: Player computes verdict      -->  Y(B) = 0 XOR 1 = 1  (verdict announced)
```

Now tighten the budget. Suppose the player is allowed only **3 bit-probes** (a hard deadline), and the rare correction $e_2$ equals `1` only $1\%$ of the time. Reading the 2-bit pointer `w_0` and the 1-bit heading `a_2` uses all 3 probes and gets the answer right $99\%$ of the time, whereas **100% logical certainty** requires a 4th probe to read `e_2`. Papers 1 to 4 study the cliffs separating near-certainty from 100% certainty under such deadlines.

### Step 4: From One Book to the Universe $\Omega$ of Possible Worlds

Watching a single run on one book cannot explain why computation costs work. On the single toy book in Step 3, the trivial one-line program `return 1` reads zero bits and outputs the right winner, because it only fails on *other* books the machine could have received.

To measure computational work, we track the **universe of possible worlds** $\Omega = \{0, 1\}^n$ and watch how the set of **still-consistent worlds** $S_t \subseteq \Omega$ shrinks as observations arrive:

- Before reading anything: $S_0 = \Omega$.
- After each observation $z_t$: the surviving set splits into disjoint subsets (**fibers**) according to the answer seen.
- Stopping rule for certainty: the player can safely output `1` only when every surviving book in $S_t$ has $Y(B) = 1$ (a **monochromatic fiber**).

Let $\Omega = \{0, 1\}^4$ be all 16 possible 4-bit books $(b_0, b_1, b_2, b_3)$, with verdict $Y = b_1 \oplus b_2$ when $b_0 = 0$ and $Y = b_2 \oplus b_3$ when $b_0 = 1$. Queries carve $\Omega$ from `16 -> 8 -> 4 -> 2` worlds:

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
                                                                               [MONOCHROMATIC: STOP AND OUTPUT 1]
```

Two lessons follow immediately. First, stopping at a 2-world monochromatic fiber lets the player skip $b_1$ altogether. Second, fiber size alone does not determine progress: two different queries can both cut 16 worlds to 8 (an identical 1-bit entropy drop), yet one (`b_0`) aligns cleanly with $Y$ while another (`b_1 XOR b_3`) leaves the surviving worlds tangled.

### Step 5: Turing Machines and Spacetime Boards

When a deterministic Turing machine runs for $T$ steps on an input book $x$, its execution traces a **2D spacetime grid**: the horizontal axis $X$ is tape position and the vertical axis $t$ is time ($0, 1, \dots, T$). Michael Paterson (1972) introduced spatial tiling for single-tape machines. In 2025, Ryan Williams combined spacetime tiling with James Cook and Ian Mertz's catalytic tree evaluation (2024) to simulate multitape Turing machines running in time $T$ using $O(\sqrt{T\log T})$ deterministic space.

Tiling the $X \times T$ grid into rectangular **boards** of tape width $a$ and time height $b$ produces two kinds of boundary interfaces:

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

- **Vertical interfaces (bottom $\to$ top):** the $a$ tape symbols inside the tile at the start and end of epoch $e$.
- **Horizontal interfaces (left $\leftrightarrow$ right):** the head-crossing records whenever a head steps across a tile seam.

Keeping both interfaces small while reusing borrowed memory drives the simulations below $\sqrt{T}$ space in Papers 10, 14, 15, 18, 19 and 20; proving that no tiling can keep interfaces small on a given model drives the lower bounds in Papers 9, 11, 12, 13 and 21.

---

## Part II: Three Concrete Mechanisms

### Mechanism 1: Borrowing Dirty Memory Without Wiping It (Catalytic Computing)

Imagine your service has 1 KB of clean RAM sitting next to a 10 GB buffer owned by another process. You are strictly forbidden from corrupting that 10 GB buffer: when your function returns, every bit must match its original value. Can that arbitrary, unknown "dirty" buffer still help you compute using less clean RAM?

Buhrman, Cleve, Koucký, Loff and Speelman (2014) proved that the answer is yes. Cook and Mertz (2024) then gave a catalytic algorithm for tree evaluation in space $O(\log n \cdot \log\log n)$, and Williams (2025) combined spacetime tiling with tree evaluation to simulate multitape Turing machines running in time $T$ in $O(\sqrt{T\log T})$ space.

#### Four-Line XOR Borrowing

Suppose a dirty register `buf` initially holds unknown bits `c`, and you want to store `x` inside it temporarily:

```text
Start:      buf = c                 (unknown data; must be preserved)
1. Borrow:  buf = buf XOR x         (buf now holds c XOR x)
2. Use:     ... read buf while tracking the offset ...
3. Restore: buf = buf XOR x         (buf is now (c XOR x) XOR x = c)
```

To compute a **nonlinear** product `x * y` (the AND of two bits, or multiplication over $\mathbb{F}_{2^k}$) when `buf_a` holds `c_a XOR x` and `buf_b` holds `c_b XOR y`, multiplying directly creates dirty cross-terms:
$$(c_a \oplus x)(c_b \oplus y) \;=\; c_a c_b \;\oplus\; c_a y \;\oplus\; x c_b \;\oplus\; x y.$$
XORing into a dirty output register `buf_z` (initially holding `c_z`) across **four reversible steps** cancels every dirty term mod 2:

| Step | Action on `buf_a` | Action on `buf_b` | Value XORed into `buf_z` |
|---:|---|---|---|
| 1 | `buf_a = c_a ^ x` | `buf_b = c_b ^ y` | `(c_a ^ x)(c_b ^ y) = c_a c_b ^ c_a y ^ x c_b ^ x y` |
| 2 | toggle `x` off (`c_a`) | keep `c_b ^ y` | `c_a (c_b ^ y)      = c_a c_b ^ c_a y` |
| 3 | toggle `x` on (`c_a ^ x`) | toggle `y` off (`c_b`) | `(c_a ^ x) c_b      = c_a c_b ^ x c_b` |
| 4 | toggle `x` off (`c_a`) | keep `c_b` | `c_a c_b            = c_a c_b` |
| **Net** | **restored to `c_a`** | **restored to `c_b`** | **All dirt cancels: `buf_z = c_z ^ (x * y)`** |

In the right column, `c_a c_b` appears 4 times, `c_a y` appears twice, `x c_b` appears twice, and `x * y` appears once. Both input registers return to `c_a` and `c_b`, and `buf_z` absorbs `x * y` on top of `c_z`. Papers 6, 7, 10, 14, 15, 18 and 19 extend this cancellation to 3-register straight-line products, packed finite-field indicators and nested catalytic board trees.

---

### Mechanism 2: Cutting a One-Tape Execution With Shifted Tiles

Why does a single read/write work tape allow space $O(T^{2/5}\log^{3/5} T)$ (with the $2/5$ exponent first published by OpenAI, October 2026, and the explicit logarithmic factor in Paper 15)? A central ingredient is Paterson's shifted tile-cutting lemma: even when a head moves unpredictably (non-obliviously) and hovers over one hot spot, averaging over tile shifts isolates that hot spot inside a single tile.

#### Concrete 12-Step Walkthrough (Width $a = 3$)

Suppose a 1-tape head runs for $T = 12$ steps starting at cell `0`, bouncing repeatedly between cells `3`, `4` and `5`:

```text
Time t:   0   1   2   3   4   5   6   7   8   9  10  11  12
Cell x:   0 ->1 ->2 ->3 ->4 ->3 ->4 ->5 ->4 ->3 ->4 ->5 ->4
```

Each step crosses one undirected seam `{u, u+1}` between adjacent cells. Partition the tape into tiles of width $a = 3$ by choosing a shift $r \in \{0, 1, 2\}$ and placing tile seams at all edges `{u, u+1}` with $u \equiv r \pmod 3$:

| Shift $r$ | Seam locations | Steps that cross a seam | Total crossings |
|---:|---|---|---:|
| $r = 0$ | `(0,1)`, `(3,4)`, `(6,7)` | steps 1, 4, 5, 6, 9, 10 | **6** |
| $r = 1$ | `(1,2)`, `(4,5)`, `(7,8)` | steps 2, 7, 8, 11, 12 | **5** |
| $r = 2$ | `(2,3)`, `(5,6)`, `(8,9)` | step 3 | **1** |

Because every step crosses exactly one residue class modulo $a = 3$, the counts sum to $6 + 5 + 1 = 12 = T$. Their average is $T / a = 4$, so by pigeonhole at least one shift has at most $\lfloor T / a \rfloor$ crossings. Here shift $r = 2$ places the entire hot spot `{3, 4, 5}` inside one tile `[3, 4, 5]`, cutting boundary traffic from 6 crossings down to **1**.

In Paper 15, choosing the shift $r$ that minimizes total crossings bounds horizontal seam records by $O(T / a)$ while each tile's vertical tape interface has width $a$. Splitting time into epochs and evaluating the resulting sparse tile graph with 4-bank characteristic-2 catalytic borrowing balances the tile width, epoch length and recursion depth at space $O(T^{2/5}\log^{3/5} T)$. (For two unrestricted work tapes, the crossing graph can realize a Beneš permutation network with linear treewidth, so this tiling method stops at Williams's $O(\sqrt{T\log T})$; Paper 19.)

---

### Mechanism 3: Five Statistics That Cannot Tell Two Summaries Apart, and One That Can

Suppose Alice holds a record $x$ and Bob holds a record $y$, each with three independent uniform parts: a 1-bit sign ($x_1$ for Alice, $y_1$ for Bob), a metadata header of $m$ bits ($P$ for Alice, $Q$ for Bob), and a join key of $m$ bits ($A(x)$ for Alice, $B(y)$ for Bob). They want the masked inner-product verdict:
$$Y(x, y) \;=\; (-1)^{\,x_1 \;+\; y_1 \;+\; A(x)\cdot B(y)}.$$

Compare two public summaries of $m$ bits each handed to Alice and Bob before they talk: the **Join-Key Hash** $H = A(x) \oplus B(y)$ and the **Metadata Hash** $D = P \oplus Q$.

| Measurement | Join-Key Hash $H = A(x)\oplus B(y)$ | Metadata Hash $D = P\oplus Q$ |
|---|---|---|
| Shannon entropy | $m$ bits | $m$ bits |
| Mutual information with verdict $I(\text{hash}; Y)$ | $0$ bits | $0$ bits |
| Alice's joint distribution $(x, \text{hash}, Y)$ | product uniform | identical product uniform |
| Bob's joint distribution $(y, \text{hash}, Y)$ | product uniform | identical product uniform |
| Residual conditional mutual info $I(x; y \mid \text{hash})$ | $m$ bits | $m$ bits |
| **Conditional mutual information of join keys $I(A(x); B(y) \mid \text{hash})$** | **$m$ bits** | **$0$ bits** |
| **Interactive communication needed to find $Y$** | **2 bits (exact)** | **$\Omega(m)$ bits (bias $\le 2^{(c-m)/2}$)** |

With $H$, Alice recovers $B(y) = A(x) \oplus H$, computes $A(x)\cdot B(y) \oplus x_1$, and sends 1 bit to Bob; Bob XORs $y_1$ and outputs $Y$. With $D$, $A(x)$ and $B(y)$ remain independent even after fixing $P$ and $Q$, so any protocol sending $c$ bits has mean bias at most $2^{(c-m)/2}$.

#### Detecting the Difference: 4-Cycle Holonomy

Take any 4-cycle of compatible pairs $(x, y) \to (x, y') \to (x', y') \to (x', y) \to (x, y)$ inside one fixed value of the summary and multiply the four verdicts around the loop:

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
               (the pads x_1, x'_1, y_1, y'_1 appear twice and cancel)
```

Inside any fiber $H = h$, sharing $x$ forces $B(y) = A(x) \oplus h = B(y')$ and sharing $y$ forces $A(x') = A(x)$, so $\mathrm{Hol}_Y(C_4) \equiv +1$ (a **flat** fiber admitting a 2-bit protocol). Inside a fiber of $D$, $A$ and $B$ vary freely, so $\mathrm{Hol}_Y(C_4)$ takes both $+1$ and $-1$ (a **curved** fiber enforcing $\Omega(m)$ communication). Paper 13 lifts this obstruction from $\mathbb{Z}_2$ to the non-abelian simple group $A_5$, where $[A_5, A_5] = A_5$ kills every abelian character while Peter–Weyl representation decay preserves the $\Omega(m)$ communication bound.

---

## Where to Go Next and How to Check

- **[`README.md`](README.md):** The five main results with exact machine models, closest prior work and Lean 4 scope.
- **[`papers/README.md`](papers/README.md):** All 21 documents sorted into **Papers**, **Notes** and **Technical reports** with links to summaries, LaTeX and PDFs:
  - Row 1 (minor-closed circuits): [Paper 14 PDF](https://monadic.github.io/complexity/pdfs/paper14-minor-closed-cvp-wall-divide-and-conquer-and-sub-two-fifths-space.pdf) and [Paper 10 PDF](https://monadic.github.io/complexity/pdfs/paper10-sub-sqrt-planar-genus-cvp-and-dimension-free-ram-space.pdf)
  - Row 2 (one-tape SAT time bounds): [Paper 9 PDF](https://monadic.github.io/complexity/pdfs/paper9-exact-algebraic-sat-ph-separator-bounds.pdf)
  - Row 3 (one work tape and few-reversal extensions): [Paper 15 PDF](https://monadic.github.io/complexity/pdfs/paper15-nonoblivious-one-tape-sub-sqrt-space-and-hybrid-phase-diagrams.pdf) and [Paper 18 PDF](https://monadic.github.io/complexity/pdfs/paper18-bounded-reversal-multitape-and-frobenius-barriers.pdf)
  - Row 4 (three-register product): [Paper 6 PDF](https://monadic.github.io/complexity/pdfs/paper6-catalytic-algebraic-pebbling.pdf)
  - Row 5 (two-round catalytic communication): [Paper 8 PDF](https://monadic.github.io/complexity/pdfs/paper8-nondet-alternating-catalytic-and-witness-work.pdf)
- **[`verification/README.md`](verification/README.md):** Paper-by-paper table separating what is proved on paper, what Lean 4 checks and what Python/C++ replay.
- **[`llms.txt`](llms.txt):** Concise machine-readable index.

Run the local checks from the repository root with `python3 -B verify_all.py` (add `--lean`, `--cpp`, `--full` or `--all`).
