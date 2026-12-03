# Accessibility

qedshare is a command-line tool with a documentation website. We want both to be usable with
screen readers, braille displays, screen magnifiers, voice control and keyboard-only setups.

## What is supported

- **Plain text in and out.** The CLI reads plain text and writes plain text: no colors, no
  cursor movement, no progress bars, no interactive prompts and no animations. A screen reader or
  braille display reads its output the way it reads any other command's output.
- **Clear errors.** Error messages are full sentences on standard error, starting with
  `qedshare: error:`. They say what went wrong and, where possible, what to do. A bad share is
  named by its file or line number, and a mistyped word by its position (`word 4 is not in the
  word list`).
- **Exit codes.** `0` means success, `1` an error, `2` bad usage, so scripts and other tools can
  act on the result without reading the text.
- **Word shares for reading, speaking and writing.** `split --words` writes shares as words from
  the BIP-39 English list instead of hex. Words are easier to read aloud, dictate, write by hand
  and check than long hex strings. When reading them back, case and spacing do not matter, and
  the first 4 letters of each word are enough. `qedshare convert` turns hex shares into words
  and back.
- **Files or standard input.** Shares can come from files (`combine share-1.txt share-2.txt`) or
  one per line on standard input, so they can be read from whatever tool or format suits you.
- **Help in the terminal.** `qedshare --help` covers every command, option and limit.
- **Documentation.** The README is plain Markdown. The
  [API docs](https://khaledsaeed18.github.io/qedshare/) are generated HTML with headings,
  text links and tables, and can be read and navigated with a keyboard.

## Known limitations

- **Hex shares are long.** A hex share has hundreds of characters, which is tiring to read with a
  screen reader or braille display. Word shares are shorter to read. Even so, a word share for a
  large secret can be over a hundred words. Word shares are not available for secrets over
  `223 − 16k` bytes (threshold `k`), or for thresholds of 14 or more.
- **Diagrams in the README.** Some README sections use Mermaid diagrams, which screen readers may
  not read well. The text around each diagram explains the same steps, and the
  [Guarantees](README.md#guarantees) table lists every theorem in text.
- **Math notation.** The README and API docs use Unicode math (`GF(2⁸)`, `Σ`, `≤`, subscripts),
  which some screen readers pronounce poorly or skip.
- **Only English.** The CLI, its messages, the documentation and the word list are in English
  only.
- **No formal audit.** The documentation site has not been checked against WCAG with assistive
  technology.

## Reporting a barrier

If something gets in your way, please open an issue with the
[accessibility template](https://github.com/KhaledSaeed18/qedshare/issues/new?template=accessibility.yml).
Say what you were trying to do, your setup (assistive technology, terminal or browser, operating
system), and what got in the way. **Never include a real secret or real shares.** Barriers are
treated as bugs.
