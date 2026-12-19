document.querySelectorAll("form[data-confirm]").forEach((form) => {
  form.addEventListener("submit", (event) => {
    const message =
      form.getAttribute("data-confirm") || "Permanently delete this record?";
    if (!window.confirm(message)) event.preventDefault();
  });
});