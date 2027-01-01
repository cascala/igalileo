---
title: Live documents
---

# Live documents

A live document is a plain text file whose name ends in `.md`. You write ordinary Markdown, and the math in it is live:
change a number, and every result, plot and sentence follows. You can read it here or put it on your own website.

This guide is such a document. Press **Edit text** above to see how it is written. The [ball](?doc=ball) and the
[coin](?doc=coin) are two more.

## A calculation

Start a line with three backticks and the word `galileo`, write your code, and close with three backticks:

````
```galileo
side = 3;
area = side^2
```
````

It becomes a block that readers can change:

```galileo
side = 3;
area = side^2
```

The document runs from top to bottom, and a block can use everything defined above it. A line that ends in `;` shows
no result.

## A result inside a sentence

Write `` `= area` `` in the text, and the value takes its place: a square with side `= side` has area `= area`. Any
expression works, such as `` `= round(eval(sqrt(area + 1)), 3)` ``, which gives `= round(eval(sqrt(area + 1)), 3)`.

Values work inside math too: `` $d = \sqrt2 \cdot `= side` \approx `= round(eval(sqrt(2)*side), 2)`$ `` shows as
$d = \sqrt2 \cdot `= side` \approx `= round(eval(sqrt(2)*side), 2)`$. With `round(x, 2)` there are always two decimals.

Names that are set further down work as well. The sentence then shows their value at the end of the document.

## Hiding the code

Write `galileo hide` after the backticks to show only the result. Readers can still open the code.

```galileo hide
plot(x^2, x, 0, 2*side)
```

## Formulas, tables and pictures

Put a formula between dollar signs: `$a^2 + b^2 = c^2$` gives $a^2 + b^2 = c^2$. Tables, lists, links and pictures are
written as in any Markdown file. HTML tags are shown as text.

## Settings

The lines between the two `---` at the top are optional. `title` names the browser tab. `explain: brief` shows
Galileo's short explanation under every result.

## Sharing it

* **Copy link** puts the whole document in the link itself. Nothing is uploaded.
* **Download** saves the `.md` file, with your changes.
* A file that is public on GitHub opens with **Open a link**: paste its address there, then copy the address of this
  page to share it.

## On your own website

Two lines of HTML put a document on a page of yours:

```html
<script src="https://cascala.github.io/igalileo/embed/galileo.js" defer></script>
<div data-galileo="notes.md"></div>
```

Keep `notes.md` in the same folder as the page. Readers see it in your page's own fonts and colors, and can change
every block. Galileo runs in their browser, with nothing to install and no account.

You can also write the text in the page itself:

````html
<script type="text/markdown" class="galileo">
# Squares

```galileo
side = 3;
```

The area is `= side^2`.
</script>
````

This works anywhere you can add a `<script>` tag. The [example page](../embed/example.html) is a template to start from.

## Single blocks in a page

If your page is already written in HTML, add the same script line and mark only the math:

```html
<pre class="galileo">integrate(x*sin(x), x)</pre>
```

Each block gets its own **Run** button, and a block can use what an earlier one defined. Three options go in the
`<pre>` tag:

| Option | What it does |
|---|---|
| `data-autorun` | runs the block when the page opens |
| `data-hidden` | hides the block and runs it before any other, for settings |
| `data-readonly` | readers can run the block but not change it |

## Without internet

[galileo-embed.zip](../embed/galileo-embed.zip) holds the script and everything it needs. Keep the files next to your
pages and write `<script src="galileo.js" defer></script>`. A page opened straight from a folder or a USB stick cannot
read a separate `.md` file, so write the text in the page itself there.
