# PNG Squeeze v2 — Lossless PNG Compressor

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Wahyupurnomoaji21/png-squeeze-01-run-20261127-v2/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Wahyupurnomoaji21/png-squeeze-01-run-20261127-v2/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A submission to the [make.fun bounty "Squeeze screenshots into the smallest PNG, 27 November 2026"](https://make.fun/bounty/png-squeeze-01-run-20261127) ($100).

Practice-set score: **725,890 / 1,000,000** — 8/8 instances answered,
deterministic byte-for-byte across two runs, vs v1 at 708,062 and the house
baseline fixed-paeth 1.0.0 at 420,399. Run time ~36 s of the 60 s budget
(measured from direct runs; the local grade-local harness times out on this
shared VM, while the bot's own CPU is ~36 s).

## What it does

`main.ts` (Node 22, built-in modules only) answers all 8 instances of a set
in one run: it reads each 1280×720 RGBA screenshot from
`/input/<id>/image.png` and writes a lossless PNG to
`/output/<id>/image.png` — every channel of every pixel exact, including the
colour of fully transparent pixels.

## How it squeezes

1. **Decode** — parses the input PNG (all five filters) to RGBA.
2. **Colour-type reduction** — per instance it tries every lossless form the
   image admits: palette (≤256 colours, ordered by frequency and by a
   greedy nearest-neighbour walk through colour space, transparent entries
   first so tRNS stays short), grey / grey+alpha, RGB / RGBA, and the
   single-transparent-value tRNS key form.
3. **Two-pass filters** — a first pass gathers the byte frequencies of a
   Paeth-filtered stream; a second pass picks, per row, the filter whose
   bytes cost fewest bits under that model. Fixed filters and a
   minimum-sum adaptive variant are screened too, all at zlib level 6, and
   the smallest wins.
4. **Optimal-parsing deflate** — one hash-chain walk per 256 KiB block finds
   every match candidate once (Pareto-pruned, good-match early exit) into a
   shared table; a greedy pass and three dynamic-programming parse rounds
   all read from it, each round re-estimating its bit costs from the
   previous round's tokens. Tokens are written as dynamic Huffman blocks
   (fixed-Huffman and stored fallbacks), and the stream is kept only when
   it beats Node zlib at level 9 on the same bytes.
5. **Verify** — the written PNG is decoded back and compared pixel by pixel
   before the run finishes; only IHDR / PLTE / tRNS / IDAT / IEND chunks,
   bit depth 8, non-interlaced, correct CRCs.

Deterministic: no clock, no randomness, no environment reads — two runs on
the same set write byte-identical outputs.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT
