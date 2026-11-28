# PDF Data Injector

A desktop app that fills a PDF template with data from an Excel sheet. You place each
Excel column on a preview of the PDF with the mouse, and the app generates one filled PDF
per row. Right-to-left text (Hebrew, Arabic) can be switched on per field.

It also has a **Signature Mode** for stamping signature images onto a PDF.

## Features

### Text injection

- **PDF template.** Load any PDF, including multi-page files. Each field can be placed on
  any page.
- **Excel data.** Load an `.xlsx` or `.xls` file. Every column becomes a field, named
  after the value in the first row.
- **Visual placement.** Click on the preview to place a field, then drag its coloured
  marker to fine-tune. **Move** repositions a field, and **Dup** adds a second copy of the
  same column so it can appear in more than one place.
- **Per-field settings.** Font size, alignment (left, centre, right) and RTL for each
  field. The font family is chosen once, from the fonts installed on the system.
- **Live preview.** The preview shows real data from the sheet. Step through the rows
  with **↑** and **↓**, or hide the text with **Show/Hide Preview**.
- **Navigation.** Zoom with the buttons or the mouse wheel, drag the background to pan,
  and move between pages with **< Prev Page** and **Next Page >**.
- **Output.** **Generate Current PDF** saves a single file for the row shown in the
  preview. **Generate PDF Files** creates a file for every row in the output folder.
- **Light and dark theme**, switched with **Toggle Theme**.

### Signature Mode

- Choose **Signature Mode** under *Operation Mode*.
- Load one or more signature images (PNG, JPG, BMP, GIF or TIFF), click on the PDF to
  place one, drag it to move it and drag its handles to resize it.
- **Create Signed PDF** saves a new file. Every placed signature is stamped at the same
  position on all pages of the document.

## Installation

Python 3 is required. Using a virtual environment is recommended.

```bash
pip install pandas openpyxl PyMuPDF customtkinter Pillow python-bidi matplotlib
```

| Library | Used for |
|---|---|
| `pandas`, `openpyxl` | Reading the Excel file |
| `PyMuPDF` (`fitz`) | Rendering the preview and writing the PDFs |
| `customtkinter` | The user interface |
| `Pillow` | Preview and signature images |
| `python-bidi` | Right-to-left text |
| `matplotlib` | Locating the file of the selected system font |

Reading the older `.xls` format also needs `xlrd`.

## Usage

Start the app:

```bash
python PDFDataInjector.py
```

### Filling a template

1. **Select PDF**, **Select Excel** and **Select Folder** (the output folder).
2. Choose the **Font Family**.
3. Place the fields. Click on the preview to place the next field that has no position
   yet, or click **Move** next to a field and then click where it should go. Drag a
   marker to adjust it. A field shows `✔ (P.n)` once it is placed, with the page number.
4. Set the size, alignment and **RTL** for each field in the sidebar. Double-clicking a
   marker also toggles RTL.
5. Check the result against a few rows with **↑** and **↓**.
6. Click **Generate Current PDF** for one file, or **Generate PDF Files** for all rows.

### Signing a PDF

1. Choose **Signature Mode** and **Select PDF**.
2. **Load New Signature Image**, then click on the PDF to place it.
3. Move and resize it as needed, then click **Create Signed PDF**.

## Notes

- **Header row.** The first row of the sheet is treated as a header: it names the fields
  and is not turned into a PDF. If the sheet has no header, tick **Include first row
  (header) in output**.
- **Sheet.** Data is read from the first sheet of the Excel file.
- **File names.** Batch output is named `output_pdf_1.pdf`, `output_pdf_2.pdf` and so on,
  in row order.
- **Fonts.** The selected font must be installed on the system and must contain the
  characters you need, especially for RTL languages.
- **RTL default.** New fields start with RTL switched on.

## Author

Stas Meirovich, stas.meirovich@gmail.com

## License

GNU General Public License v3.0.
